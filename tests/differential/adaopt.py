"""The C API of AdaOptimization from Python, through ctypes.

Only what the differential tests need: every call checks its result code, and
arrays come back as lists. ada_optimization.h describes the functions.
"""

import ctypes
import os
import sys

MINIMIZE, MAXIMIZE = 0, 1
INFINITY = 1e20

STATUS = [
    "optimal", "feasible", "infeasible", "unbounded", "iteration_limit",
    "numerical_difficulties", "nonconvex", "invalid_model",
]
CODES = [
    "ok", "null pointer", "invalid size", "invalid value",
    "workspace too small", "internal error",
]

_double_p = ctypes.POINTER(ctypes.c_double)
_int32_p = ctypes.POINTER(ctypes.c_int32)
_int64_p = ctypes.POINTER(ctypes.c_int64)


class Tolerances(ctypes.Structure):
    _fields_ = [("primal", ctypes.c_double), ("rounding", ctypes.c_double),
                ("gap", ctypes.c_double)]


class Problem(ctypes.Structure):
    _fields_ = [
        ("num_vars", ctypes.c_int32), ("num_rows", ctypes.c_int32),
        ("sense", ctypes.c_int32), ("reserved", ctypes.c_int32),
        ("cost", _double_p), ("lower", _double_p), ("upper", _double_p),
        ("a", _double_p), ("row_min", _double_p), ("row_max", _double_p),
    ]


class Solution(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int32), ("iterations", ctypes.c_int32),
        ("can_continue", ctypes.c_int32), ("reserved", ctypes.c_int32),
        ("objective", ctypes.c_double), ("dual_bound", ctypes.c_double),
        ("x", _double_p), ("row_dual", _double_p),
        ("farkas", _double_p), ("ray", _double_p),
    ]


class MixedSolution(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int32), ("nodes", ctypes.c_int32),
        ("iterations", ctypes.c_int32), ("can_continue", ctypes.c_int32),
        ("objective", ctypes.c_double), ("dual_bound", ctypes.c_double),
        ("x", _double_p), ("ray", _double_p),
    ]


class AssignmentProblem(ctypes.Structure):
    _fields_ = [
        ("num_rows", ctypes.c_int32), ("num_cols", ctypes.c_int32),
        ("cost", _int64_p), ("total", ctypes.c_int64),
        ("col_of", _int32_p), ("row_of", _int32_p),
        ("row_price", _int64_p), ("col_price", _int64_p),
    ]


class Network(ctypes.Structure):
    _fields_ = [
        ("num_nodes", ctypes.c_int32), ("num_arcs", ctypes.c_int32),
        ("supply", _int64_p), ("from_", _int32_p), ("to", _int32_p),
        ("capacity", _int64_p), ("cost", _int64_p),
    ]


class FlowSolution(ctypes.Structure):
    _fields_ = [
        ("status", ctypes.c_int32), ("iterations", ctypes.c_int32),
        ("can_continue", ctypes.c_int32), ("reserved", ctypes.c_int32),
        ("total", ctypes.c_int64), ("flow", _int64_p),
        ("potential", _int64_p), ("cut", _int32_p),
    ]


class Transportation(ctypes.Structure):
    _fields_ = [
        ("num_sources", ctypes.c_int32), ("num_destinations", ctypes.c_int32),
        ("cost", _int64_p), ("supply", _int64_p), ("demand", _int64_p),
        ("status", ctypes.c_int32), ("iterations", ctypes.c_int32),
        ("can_continue", ctypes.c_int32), ("reserved", ctypes.c_int32),
        ("total", ctypes.c_int64), ("shipped", _int64_p),
        ("source_price", _int64_p), ("destination_price", _int64_p),
    ]


def library_path():
    """Where optimization_c.gpr puts the shared library"""
    root = os.path.join(os.path.dirname(__file__), "..", "..")
    name = {"win32": "libadaoptimization.dll",
            "darwin": "libadaoptimization.dylib"}.get(
                sys.platform, "libadaoptimization.so")
    return os.path.abspath(os.path.join(root, "build", "c-lib", name))


def doubles(values):
    values = [float(v) for v in values]
    return (ctypes.c_double * max(1, len(values)))(*values)


def longs(values):
    values = [int(v) for v in values]
    return (ctypes.c_int64 * max(1, len(values)))(*values)


def integers(values):
    values = [int(v) for v in values]
    return (ctypes.c_int32 * max(1, len(values)))(*values)


class Library:
    def __init__(self, path=None):
        self.dll = ctypes.CDLL(path or library_path())
        size, i32, any_p = ctypes.c_size_t, ctypes.c_int32, ctypes.c_void_p
        for kind, sizes in (("lp", 2), ("qp", 2), ("mip", 3),
                            ("assignment", 2), ("flow", 2),
                            ("transportation", 2)):
            function = getattr(self.dll, f"adaopt_{kind}_workspace_size")
            function.restype = size
            function.argtypes = [i32] * sizes
        for name, arguments in {
            "lp_solve": [any_p, i32, any_p, any_p, size, any_p],
            "lp_certify": [any_p, any_p, any_p, size, any_p],
            "lp_verify": [any_p, any_p, any_p, size, any_p, _int32_p],
            "qp_solve": [any_p, any_p, i32, i32, any_p, any_p, size, any_p],
            "qp_certify": [any_p, any_p, any_p, any_p, size, any_p],
            "qp_verify": [any_p, any_p, any_p, any_p, size, any_p, _int32_p],
            "mip_solve": [any_p, any_p, i32, i32, i32, any_p, any_p, size,
                          any_p],
            "assignment_solve": [any_p, any_p, size],
            "flow_solve": [any_p, i32, any_p, size, any_p],
            "flow_verify": [any_p, any_p, size, any_p, _int32_p],
            "transportation_solve": [any_p, i32, any_p, size],
        }.items():
            function = getattr(self.dll, f"adaopt_{name}")
            function.restype = i32
            function.argtypes = arguments
        self.memory = ctypes.create_string_buffer(1)

    def workspace(self, size):
        """One buffer for all calls, which grows as needed"""
        if size == 0:
            raise ValueError("a size that the library refuses")
        if len(self.memory) < size:
            self.memory = ctypes.create_string_buffer(size)
        return ctypes.cast(self.memory, ctypes.c_void_p), len(self.memory)

    @staticmethod
    def check(code):
        if code != 0:
            raise RuntimeError(f"result code {code}: {CODES[code]}")

    @staticmethod
    def problem(p):
        """A Problem from a dictionary; keep the second value alive."""
        arrays = [doubles(p[name]) for name in ("cost", "lower", "upper")]
        arrays.append(doubles(v for row in p["a"] for v in row))
        arrays += [doubles(p[name]) for name in ("row_min", "row_max")]
        pointers = [ctypes.cast(a, _double_p) for a in arrays]
        return Problem(len(p["cost"]), len(p["a"]), p["sense"], 0,
                       *pointers), arrays

    @staticmethod
    def solution(num_vars, num_rows, values=None):
        values = values or {}
        arrays = [doubles(values.get(name, [0.0] * size)) for name, size in
                  (("x", num_vars), ("row_dual", num_rows),
                   ("farkas", num_rows), ("ray", num_vars))]
        solution = Solution(
            STATUS.index(values.get("status", "optimal")), 0, 0, 0,
            values.get("objective", 0.0), values.get("dual_bound", 0.0),
            *[ctypes.cast(a, _double_p) for a in arrays])
        return solution, arrays

    @staticmethod
    def answer(solution, arrays, num_vars, num_rows):
        x, row_dual, farkas, ray = arrays
        return {
            "status": STATUS[solution.status],
            "iterations": solution.iterations,
            "objective": solution.objective,
            "dual_bound": solution.dual_bound,
            "x": list(x)[:num_vars], "row_dual": list(row_dual)[:num_rows],
            "farkas": list(farkas)[:num_rows], "ray": list(ray)[:num_vars],
        }

    def solve_lp(self, p, max_iterations=10_000):
        problem, keep = self.problem(p)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_lp_workspace_size(n, m))
        solution, arrays = self.solution(n, m)
        self.check(self.dll.adaopt_lp_solve(
            ctypes.byref(problem), max_iterations, None, memory, size,
            ctypes.byref(solution)))
        del keep
        return self.answer(solution, arrays, n, m)

    def certify_lp(self, p, x, row_dual, rounding=1e-11):
        problem, keep = self.problem(p)
        tolerances = Tolerances(1e-7, rounding, 1e-7)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_lp_workspace_size(n, m))
        solution, arrays = self.solution(
            n, m, {"x": x, "row_dual": row_dual})
        self.check(self.dll.adaopt_lp_certify(
            ctypes.byref(problem), ctypes.byref(tolerances), memory, size,
            ctypes.byref(solution)))
        del keep
        return self.answer(solution, arrays, n, m)

    def verify_lp(self, p, answer):
        problem, keep = self.problem(p)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_lp_workspace_size(n, m))
        solution, arrays = self.solution(n, m, answer)
        verified = ctypes.c_int32(0)
        self.check(self.dll.adaopt_lp_verify(
            ctypes.byref(problem), None, memory, size,
            ctypes.byref(solution), ctypes.byref(verified)))
        del keep, arrays
        return verified.value == 1

    def solve_assignment(self, cost):
        rows, cols = len(cost), len(cost[0])
        flat = (ctypes.c_int64 * (rows * cols))(
            *[int(v) for row in cost for v in row])
        col_of = (ctypes.c_int32 * rows)()
        row_of = (ctypes.c_int32 * cols)()
        row_price = (ctypes.c_int64 * rows)()
        col_price = (ctypes.c_int64 * cols)()
        problem = AssignmentProblem(
            rows, cols, flat, 0, col_of, row_of, row_price, col_price)
        memory, size = self.workspace(
            self.dll.adaopt_assignment_workspace_size(rows, cols))
        self.check(self.dll.adaopt_assignment_solve(
            ctypes.byref(problem), memory, size))
        return {"total": problem.total, "col_of": list(col_of),
                "row_of": list(row_of), "row_price": list(row_price),
                "col_price": list(col_price)}

    #  Quadratic programs: p["q"] is the matrix.

    def solve_qp(self, p, warm=False, max_iterations=10_000):
        problem, keep = self.problem(p)
        q = doubles(v for row in p["q"] for v in row)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_qp_workspace_size(n, m))
        solution, arrays = self.solution(n, m)
        self.check(self.dll.adaopt_qp_solve(
            ctypes.byref(problem), q, int(warm), max_iterations, None,
            memory, size, ctypes.byref(solution)))
        del keep
        return self.answer(solution, arrays, n, m)

    def certify_qp(self, p, x, row_dual):
        problem, keep = self.problem(p)
        q = doubles(v for row in p["q"] for v in row)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_qp_workspace_size(n, m))
        solution, arrays = self.solution(
            n, m, {"x": x, "row_dual": row_dual})
        self.check(self.dll.adaopt_qp_certify(
            ctypes.byref(problem), q, None, memory, size,
            ctypes.byref(solution)))
        del keep
        return self.answer(solution, arrays, n, m)

    def verify_qp(self, p, answer):
        problem, keep = self.problem(p)
        q = doubles(v for row in p["q"] for v in row)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_qp_workspace_size(n, m))
        solution, arrays = self.solution(n, m, answer)
        verified = ctypes.c_int32(0)
        self.check(self.dll.adaopt_qp_verify(
            ctypes.byref(problem), q, None, memory, size,
            ctypes.byref(solution), ctypes.byref(verified)))
        del keep, arrays
        return verified.value == 1

    #  Mixed-integer programs: p["integer"] marks the integer variables.

    def solve_mip(self, p, max_nodes=200, max_solves=100_000,
                  max_iterations=10_000_000):
        problem, keep = self.problem(p)
        n, m = problem.num_vars, problem.num_rows
        memory, size = self.workspace(
            self.dll.adaopt_mip_workspace_size(n, m, max_nodes))
        x, ray = doubles([0.0] * n), doubles([0.0] * n)
        solution = MixedSolution(0, 0, 0, 0, 0.0, 0.0,
                                 ctypes.cast(x, _double_p),
                                 ctypes.cast(ray, _double_p))
        self.check(self.dll.adaopt_mip_solve(
            ctypes.byref(problem), integers(p["integer"]), max_nodes,
            max_solves, max_iterations, None, memory, size,
            ctypes.byref(solution)))
        del keep
        return {"status": STATUS[solution.status], "nodes": solution.nodes,
                "iterations": solution.iterations,
                "objective": solution.objective,
                "dual_bound": solution.dual_bound,
                "x": list(x)[:n], "ray": list(ray)[:n]}

    #  Networks: supply, and arcs as (from, to, capacity, cost)

    @staticmethod
    def network(net):
        arcs = net["arcs"]
        arrays = [longs(net["supply"]),
                  integers(a[0] for a in arcs), integers(a[1] for a in arcs),
                  longs(a[2] for a in arcs), longs(a[3] for a in arcs)]
        types = [_int64_p, _int32_p, _int32_p, _int64_p, _int64_p]
        return Network(len(net["supply"]), len(arcs), *[
            ctypes.cast(a, t) for a, t in zip(arrays, types)]), arrays

    def solve_flow(self, net, max_augmentations=2**31 - 1):
        network, keep = self.network(net)
        nodes, arcs = network.num_nodes, network.num_arcs
        flow, potential = longs([0] * arcs), longs([0] * nodes)
        cut = integers([0] * nodes)
        solution = FlowSolution(0, 0, 0, 0, 0, flow, potential, cut)
        memory, size = self.workspace(
            self.dll.adaopt_flow_workspace_size(nodes, arcs))
        self.check(self.dll.adaopt_flow_solve(
            ctypes.byref(network), max_augmentations, memory, size,
            ctypes.byref(solution)))
        del keep
        return {"status": STATUS[solution.status],
                "iterations": solution.iterations, "total": solution.total,
                "flow": list(flow)[:arcs],
                "potential": list(potential)[:nodes],
                "cut": list(cut)[:nodes]}

    def verify_flow(self, net, answer):
        network, keep = self.network(net)
        solution = FlowSolution(
            STATUS.index(answer["status"]), 0, 0, 0, answer["total"],
            longs(answer["flow"]), longs(answer["potential"]),
            integers(answer["cut"]))
        memory, size = self.workspace(self.dll.adaopt_flow_workspace_size(
            network.num_nodes, network.num_arcs))
        verified = ctypes.c_int32(0)
        self.check(self.dll.adaopt_flow_verify(
            ctypes.byref(network), memory, size, ctypes.byref(solution),
            ctypes.byref(verified)))
        del keep
        return verified.value == 1

    def solve_transportation(self, cost, supply, demand):
        sources, destinations = len(supply), len(demand)
        flat = longs(v for row in cost for v in row)
        shipped = longs([0] * (sources * destinations))
        source_price = longs([0] * sources)
        destination_price = longs([0] * destinations)
        problem = Transportation(
            sources, destinations, flat, longs(supply), longs(demand),
            0, 0, 0, 0, 0, shipped, source_price, destination_price)
        memory, size = self.workspace(
            self.dll.adaopt_transportation_workspace_size(
                sources, destinations))
        self.check(self.dll.adaopt_transportation_solve(
            ctypes.byref(problem), 2**31 - 1, memory, size))
        return {"status": STATUS[problem.status],
                "iterations": problem.iterations, "total": problem.total,
                "shipped": [list(shipped)[i * destinations:
                                          (i + 1) * destinations]
                            for i in range(sources)],
                "source_price": list(source_price),
                "destination_price": list(destination_price)}
