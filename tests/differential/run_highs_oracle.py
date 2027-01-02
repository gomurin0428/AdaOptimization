#!/usr/bin/env python3
"""Compare the solvers with HiGHS on random problems.

Loads the shared library of optimization_c.gpr and solves each problem with
both. The statuses must be the same, and the objective values as close as the
tolerances allow (the same integer for assignments and flows). Every answer
is checked again from outside the solver, and the answers of HiGHS to linear
programs are given to the certificate checker here as well.

usage: run_highs_oracle.py [--count N] [--seed S] [--only KIND] [--jobs J]
                           [--library F]

Every problem has a number; --only and --first repeat a single one.
"""

import argparse
import collections
import concurrent.futures
from fractions import Fraction
import random
import sys
import time

import adaopt
import oracle
import problems


def close(a, b, slack=1e-6):
    return abs(a - b) <= slack * max(1.0, abs(a), abs(b))


def check_lp(library, p, counts):
    status, objective, highs = oracle.solve(p)
    answer = library.solve_lp(p)
    counts[answer["status"]] += 1
    counts["pivots"] += answer["iterations"]
    if answer["status"] != status:
        return f"{answer['status']}, but HiGHS says {status}"
    if status == "optimal":
        if not close(answer["objective"], objective):
            return f"{answer['objective']}, but HiGHS has {objective}"
        #  The checker does not depend on the solver. HiGHS lets a reduced
        #  cost have the wrong sign by up to 1e-7, so that a few of its answers
        #  need the same from the checker.
        x, row_dual = oracle.duals(highs)
        if library.certify_lp(p, x, row_dual)["status"] == "optimal":
            counts["HiGHS answers certified"] += 1
        elif library.certify_lp(p, x, row_dual, rounding=1e-7)["status"] \
                == "optimal":
            counts["certified with HiGHS's tolerance"] += 1
        else:
            return "an answer of HiGHS that is refused"
    if not library.verify_lp(p, answer):
        return "an answer that does not verify again"
    return None


def is_feasible(p, x):
    """In rational arithmetic, whether the point satisfies all constraints
    but for rounding errors"""
    x = [Fraction(v) for v in x]

    def inside(value, low, high):
        return ((low <= -problems.INFINITY
                 or value >= low - 1e-6 * max(1, abs(low)))
                and (high >= problems.INFINITY
                     or value <= high + 1e-6 * max(1, abs(high))))

    rows = [sum(Fraction(c) * v for c, v in zip(row, x) if c)
            for row in p["a"]]
    return (all(map(inside, x, p["lower"], p["upper"]))
            and all(map(inside, rows, p["row_min"], p["row_max"])))


def is_endless(p, x, ray):
    """The same for a point and a direction, in which the objective has to
    improve while no variable and no row moves towards a bound"""
    ray = [Fraction(v) for v in ray]

    def change(coefficients):
        terms = [Fraction(c) * v for c, v in zip(coefficients, ray)]
        return sum(terms) if (
            abs(sum(terms)) > 1e-10 * sum(map(abs, terms))) else 0

    def inside(step, low, high):
        return ((low <= -problems.INFINITY or step >= 0)
                and (high >= problems.INFINITY or step <= 0))

    better = change(p["cost"]) if p["sense"] == 1 else -change(p["cost"])
    return (better > 0 and is_feasible(p, x)
            and all(map(inside, ray, p["lower"], p["upper"]))
            and all(map(inside, map(change, p["a"]),
                        p["row_min"], p["row_max"])))


def check_mip(library, p, counts):
    status, objective, _ = oracle.solve(p)
    answer = library.solve_mip(p)
    counts[answer["status"]] += 1
    counts["nodes"] += answer["nodes"]
    x = answer["x"]
    if (answer["status"] in ("optimal", "unbounded")
            and any(flag and v != round(v)
                    for flag, v in zip(p["integer"], x))):
        return "a fraction where a whole number has to be"
    if answer["status"] == "unbounded":
        if not is_endless(p, x, answer["ray"]):
            return "a ray that ends, or does not get better"
        if status == "optimal":
            #  HiGHS 1.12 stops at a point of some of these problems.
            counts["HiGHS missed a ray"] += 1
            return None
    if answer["status"] != status:
        return f"{answer['status']}, but HiGHS says {status}"
    if status != "optimal":
        return None
    if not close(answer["objective"], objective):
        #  The presolve of HiGHS 1.12 loses the best points of a few problems.
        counts["HiGHS solved it again"] += 1
        objective = oracle.solve_again(p)
        if objective is None or not close(answer["objective"], objective):
            return f"{answer['objective']}, but HiGHS has {objective}"
    if not is_feasible(p, x):
        return "a point that is not feasible"
    if not close(sum(c * v for c, v in zip(p["cost"], x)), objective):
        return "an objective value that the point does not have"
    return None


def value_of(p, x):
    """The objective value in rational arithmetic of a point of a quadratic
    program, or None if the point is not feasible"""
    if not is_feasible(p, x):
        return None
    x = [Fraction(v) for v in x]
    slopes = [sum(Fraction(q) * v for q, v in zip(row, x) if q) / 2
              + Fraction(c) for row, c in zip(p["q"], p["cost"])]
    return float(sum(s * v for s, v in zip(slopes, x)))


def check_qp(library, p, counts):
    status, objective = oracle.solve_qp(p)
    answer = library.solve_qp(p)
    #  At once from this answer to a problem that differs a little: any other
    #  call would use the workspace for something else.
    near = p | {"cost": [c + 0.01 * (j % 3 - 1)
                         for j, c in enumerate(p["cost"])]}
    warm = library.solve_qp(near, warm=True)
    cold = library.solve_qp(near)
    counts[answer["status"]] += 1
    counts["steps"] += answer["iterations"]
    if answer["status"] != status:
        return f"{answer['status']}, but HiGHS says {status}"
    if not library.verify_qp(p, answer):
        return "an answer that does not verify again"
    if status == "optimal":
        value = value_of(p, answer["x"])
        if value is None or not close(value, answer["objective"]):
            return "a point that is not feasible or has another value"
        if objective is None:
            counts["HiGHS gave up"] += 1
        elif not close(value, objective):
            if value > objective:
                return f"{value}, but HiGHS has {objective}"
            #  A feasible point with a lower value: the one of HiGHS is not
            #  the best. What it adds to the quadratic term explains a small
            #  difference, but its solver also stops too early at times.
            counts["HiGHS too high"] += 1
    counts["steps from another answer"] += warm["iterations"]
    if warm["status"] != cold["status"]:
        return f"{cold['status']}, but {warm['status']} from another answer"
    if warm["status"] == "optimal" and not close(
            warm["objective"], cold["objective"]):
        return f"{cold['objective']}, but {warm['objective']} from another"
    return None


def check_assignment(library, cost, counts):
    rows, cols = len(cost), len(cost[0])
    size = max(1, max(abs(v) for row in cost for v in row))
    p = {"sense": 0, "cost": [v / size for row in cost for v in row],
         "a": [[1 if j // cols == i else 0 for j in range(rows * cols)]
               for i in range(rows)]
         + [[1 if j % cols == i else 0 for j in range(rows * cols)]
            for i in range(cols)],
         "lower": [0] * (rows * cols), "upper": [1] * (rows * cols),
         "row_min": [1] * rows + [-problems.INFINITY] * cols,
         "row_max": [1] * (rows + cols)}
    status, _, highs = oracle.solve(p)
    if status != "optimal":
        return f"HiGHS says {status}"
    #  HiGHS returns a vertex, which is an assignment: its exact cost
    x, _ = oracle.duals(highs)
    least = sum(cost[j // cols][j % cols]
                for j, v in enumerate(x) if v > 0.5)
    answer = library.solve_assignment(cost)
    if sorted(set(answer["col_of"])) != sorted(answer["col_of"]):
        return "a column that two rows have"
    total = sum(cost[i][j] for i, j in enumerate(answer["col_of"]))
    counts["optimal"] += 1
    if total != answer["total"]:
        return f"a total of {answer['total']} that is {total}"
    #  Floating-point tolerances can make HiGHS stop at a worse vertex if the
    #  costs differ by less; the exact answer is never worse.
    counts["HiGHS worse by rounding"] += total < least
    if total > least or (total < least and size <= 1000):
        return f"{total}, but HiGHS has {least}"
    return None


def exact_total(p, highs):
    """What a vertex of a problem in whole numbers costs"""
    x, _ = oracle.duals(highs)
    return sum(c * round(v) for c, v in zip(p["cost"], x))


def check_flow(library, net, counts):
    p = problems.network_lp(net)
    status, _, highs = oracle.solve(p)
    answer = library.solve_flow(net)
    counts[answer["status"]] += 1
    counts["paths"] += answer["iterations"]
    if answer["status"] != status:
        return f"{answer['status']}, but HiGHS says {status}"
    if not library.verify_flow(net, answer):
        return "an answer that does not verify again"
    if status == "optimal" and answer["total"] != exact_total(p, highs):
        return f"{answer['total']}, but HiGHS has {exact_total(p, highs)}"
    return None


def check_transportation(library, problem, counts):
    cost, supply, demand = problem
    p = problems.transportation_lp(problem)
    status, _, highs = oracle.solve(p)
    answer = library.solve_transportation(cost, supply, demand)
    counts[answer["status"]] += 1
    if answer["status"] != status:
        return f"{answer['status']}, but HiGHS says {status}"
    if status != "optimal":
        return None
    shipped = answer["shipped"]
    if (any(sum(row) > s for row, s in zip(shipped, supply))
            or [sum(col) for col in zip(*shipped)] != demand
            or min(min(row) for row in shipped) < 0):
        return "goods that do not add up"
    total = sum(c * v for costs, row in zip(cost, shipped)
                for c, v in zip(costs, row))
    if not total == answer["total"] == exact_total(p, highs):
        return f"{answer['total']}, but HiGHS has {exact_total(p, highs)}"
    return None


KINDS = {
    **{name: (make, check_lp) for name, make in problems.LINEAR.items()},
    **{name: (make, check_mip) for name, make in problems.MIXED.items()},
    **{name: (make, check_qp) for name, make in problems.QUADRATIC.items()},
    "assignment": (problems.assignment, check_assignment),
    "flow": (problems.network, check_flow),
    "transportation": (problems.transportation, check_transportation),
}


def run(kind, options):
    """The failures of one kind, and a report"""
    make, check = KINDS[kind]
    library = adaopt.Library(options.library)
    counts, lines = collections.Counter(), []
    crashes = oracle.quadratic_solver.crashes
    start = time.perf_counter()
    for number in range(options.first, options.first + options.count):
        problem = make(random.Random(f"{options.seed}/{kind}/{number}"))
        trouble = check(library, problem, counts)
        if trouble:
            lines.append(
                f"FAILED --only '{kind}' --first {number} --count 1 "
                f"--seed {options.seed}: {trouble}")
    failures = len(lines)
    seconds = time.perf_counter() - start
    counts["HiGHS crashed"] = oracle.quadratic_solver.crashes - crashes
    found = ", ".join(f"{name} {count}"
                      for name, count in sorted(counts.items()) if count)
    lines.append(f"{kind}: {options.count} problems, {failures} failures, "
                 f"{seconds:.1f} s ({found})")
    return failures, "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--count", type=int, default=100,
                        help="problems of each kind")
    parser.add_argument("--first", type=int, default=0)
    parser.add_argument("--seed", type=int, default=1)
    parser.add_argument("--only", choices=KINDS, help="one kind")
    parser.add_argument("--jobs", type=int, default=2,
                        help="kinds that run at the same time")
    parser.add_argument("--library", help="the shared library")
    options = parser.parse_args()
    kinds = [options.only] if options.only else list(KINDS)

    print("HiGHS", oracle.version(), flush=True)
    failures = 0
    with concurrent.futures.ProcessPoolExecutor(options.jobs) as pool:
        for count, report in pool.map(run, kinds, [options] * len(kinds)):
            failures += count
            print(report, flush=True)
    print(f"{len(kinds) * options.count} problems, {failures} failures")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
