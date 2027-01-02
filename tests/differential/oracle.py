"""HiGHS as the reference: linear, mixed-integer and quadratic programs.

Uses the highspy package, or else the copy of the same module that SciPy
bundles. Problems are the dictionaries of adaopt.py, with "integer" (a list of
bool) and "q" (a symmetric matrix) where they apply.
"""

import multiprocessing

import numpy as np

try:
    from highspy import _core as core
except ImportError:
    from scipy.optimize._highspy import _core as core

INFINITY = 1e20


def _infinite(values):
    values = np.array(values, dtype=np.float64)
    values[values >= INFINITY] = core.kHighsInf
    values[values <= -INFINITY] = -core.kHighsInf
    return values


def _columns(matrix, num_rows, num_cols):
    """The nonzeros of a dense matrix by columns: starts, rows, values"""
    a = np.array(matrix, dtype=np.float64).reshape(num_rows, num_cols).T
    cols, rows = np.nonzero(a)
    starts = np.searchsorted(cols, np.arange(num_cols + 1))
    return (starts.astype(np.int32), rows.astype(np.int32), a[cols, rows])


def _model(p):
    n, m = len(p["cost"]), len(p["a"])
    lp = core.HighsLp()
    lp.num_col_, lp.num_row_ = n, m
    lp.sense_ = (core.ObjSense.kMaximize if p["sense"] == 1
                 else core.ObjSense.kMinimize)
    lp.col_cost_ = np.array(p["cost"], dtype=np.float64)
    lp.col_lower_, lp.col_upper_ = _infinite(p["lower"]), _infinite(p["upper"])
    lp.row_lower_ = _infinite(p["row_min"])
    lp.row_upper_ = _infinite(p["row_max"])
    starts, rows, values = _columns(p["a"], m, n)
    lp.a_matrix_.format_ = core.MatrixFormat.kColwise
    lp.a_matrix_.num_col_, lp.a_matrix_.num_row_ = n, m
    lp.a_matrix_.start_ = starts
    lp.a_matrix_.index_ = rows
    lp.a_matrix_.value_ = values
    if any(p.get("integer", [])):
        lp.integrality_ = [
            core.HighsVarType.kInteger if flag else
            core.HighsVarType.kContinuous for flag in p["integer"]]
    model = core.HighsModel()
    model.lp_ = lp
    if "q" in p:
        #  The lower triangle, by columns
        starts, rows, values = _columns(np.tril(np.array(p["q"], float)), n, n)
        model.hessian_.dim_ = n
        model.hessian_.format_ = core.HessianFormat.kTriangular
        model.hessian_.start_ = starts
        model.hessian_.index_ = rows
        model.hessian_.value_ = values
    return model


def _run(p, presolve):
    highs = core._Highs()
    highs.setOptionValue("output_flag", False)
    highs.setOptionValue("threads", 1)
    highs.setOptionValue("mip_rel_gap", 0.0)
    highs.setOptionValue("mip_abs_gap", 1e-9)
    #  The quadratic solver does not always come to an end.
    highs.setOptionValue("time_limit", 2.0 if "q" in p else 60.0)
    if not presolve:
        highs.setOptionValue("presolve", "off")
    if highs.passModel(_model(p)) == core.HighsStatus.kError:
        raise RuntimeError("HiGHS refuses the model")
    highs.run()
    return highs


def _is_feasible(p):
    """Whether a point satisfies the constraints, or None if HiGHS does not
    know"""
    p = {name: value for name, value in p.items() if name != "q"}
    found = _run(p | {"cost": [0.0] * len(p["cost"])}, presolve=True)
    return {core.HighsModelStatus.kInfeasible: False,
            core.HighsModelStatus.kOptimal: True}.get(found.getModelStatus())


def _has_ray(p):
    """Whether a convex quadratic program that is feasible is unbounded: it is
    if a direction that the constraints allow for ever improves the linear
    part and leaves the quadratic one alone."""
    n, q = len(p["cost"]), [list(row) for row in p["q"]]
    ray = {
        "sense": 0, "cost": p["cost"], "a": q + [list(r) for r in p["a"]],
        "lower": [-1 if v <= -INFINITY else 0 for v in p["lower"]],
        "upper": [1 if v >= INFINITY else 0 for v in p["upper"]],
        "row_min": [0] * n + [-INFINITY if v <= -INFINITY else 0
                              for v in p["row_min"]],
        "row_max": [0] * n + [INFINITY if v >= INFINITY else 0
                              for v in p["row_max"]]}
    highs = _run(ray, presolve=True)
    if highs.getModelStatus() != core.HighsModelStatus.kOptimal:
        raise RuntimeError(f"no answer: {highs.getModelStatus()}")
    return highs.getObjectiveValue() < -1e-6


def _quadratic(p, presolve):
    """The least value that the quadratic solver finds, or None"""
    highs = _run(p, presolve)
    if highs.getModelStatus() == core.HighsModelStatus.kOptimal:
        return highs.getObjectiveValue()
    return None


def _serve(pipe):
    while True:
        try:
            question = pipe.recv()
        except EOFError:
            return
        pipe.send(_quadratic(*question))


class QuadraticSolver:
    """The quadratic solver of HiGHS in a process of its own. That of HiGHS
    1.12, which SciPy bundles, writes outside its memory in some small
    problems, and the process stops then or a few problems later. A problem
    gets a second process. HiGHS 1.16.1 does not do this."""

    def __init__(self):
        self.pipe = None
        self.crashes = 0

    def _start(self):
        #  A new process on every system, not a copy of this one
        context = multiprocessing.get_context("spawn")
        self.pipe, other = context.Pipe()
        context.Process(target=_serve, args=(other,), daemon=True).start()
        other.close()

    def solve(self, p, presolve):
        for _ in range(2):
            if self.pipe is None:
                self._start()
            try:
                self.pipe.send((p, presolve))
                return self.pipe.recv()
            except (EOFError, OSError):
                self.crashes += 1
                self.pipe = None
        return None


quadratic_solver = QuadraticSolver()


def solve_qp(p):
    """The status, and the objective value if HiGHS finds it. Its solver adds
    a small multiple of the identity to the quadratic term, so that it cannot
    tell which problems are unbounded; linear programs do."""
    if not _is_feasible(p):
        return "infeasible", None
    if _has_ray(p):
        return "unbounded", None
    for presolve in (True, False):
        value = quadratic_solver.solve(p, presolve)
        if value is not None:
            return "optimal", value
    return "optimal", None


def solve(p, presolve=True):
    """status ("optimal", "infeasible" or "unbounded"), the objective value
    and the solver, for a linear or mixed-integer program"""
    status = core.HighsModelStatus
    highs = _run(p, presolve)
    if presolve and highs.getModelStatus() != status.kOptimal:
        highs = _run(p, presolve=False)
    if highs.getModelStatus() == status.kOptimal:
        return "optimal", highs.getObjectiveValue(), highs
    #  HiGHS 1.12 calls some unbounded problems infeasible, or cannot tell.
    #  Without an objective it nearly always can.
    feasible = _is_feasible(p)
    if feasible:
        return "unbounded", None, highs
    if feasible is False or highs.getModelStatus() == status.kInfeasible:
        return "infeasible", None, highs
    return str(highs.getModelStatus()), None, highs


def solve_again(p):
    """The objective value of a mixed-integer program, without presolve and
    with whole numbers that are whole: HiGHS also takes one that is off by
    1.0E-6, and its value is then a little too good."""
    status, _, highs = solve(p, presolve=False)
    if status != "optimal":
        return None
    x, _ = duals(highs)

    def fixed(bounds):
        return [round(v) if whole else bound
                for v, whole, bound in zip(x, p["integer"], bounds)]

    return solve(p | {"lower": fixed(p["lower"]), "upper": fixed(p["upper"]),
                      "integer": []})[1]


def duals(highs):
    """x and the multipliers of the rows of the last solution"""
    solution = highs.getSolution()
    return list(solution.col_value), list(solution.row_dual)


def version():
    return core._Highs().version()
