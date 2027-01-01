"""Solves mixed-integer programs with and without presolve and lists those
that presolve gets wrong. An answer counts as wrong only if the other run has
a point that is feasible in rational arithmetic and better.
usage: scipy_check.py known | scipy_check.py SEED FIRST COUNT"""
import collections
import random
import sys
import time
from fractions import Fraction as F

import oracle
import problems

INF = problems.INFINITY


def make(kind, seed, number):
    return problems.MIXED[kind](random.Random(f"{seed}/{kind}/{number}"))


def run(p, presolve):
    highs = oracle._run(p, presolve)
    status = str(highs.getModelStatus()).split(".k")[-1]
    x = list(highs.getSolution().col_value)
    return status, highs.getObjectiveValue(), x


def value(p, x):
    """The value of a point with its whole numbers rounded, or None if it
    violates a constraint by more than 1.0E-6"""
    x = [F(round(v)) if whole else F(v) for v, whole in zip(x, p["integer"])]
    rows = [sum(F(a) * v for a, v in zip(row, x)) for row in p["a"]]
    for v, low, high in [*zip(x, p["lower"], p["upper"]),
                         *zip(rows, p["row_min"], p["row_max"])]:
        if (low > -INF and v < F(low) - F(1, 10**6)
                or high < INF and v > F(high) + F(1, 10**6)):
            return None
    return float(sum(F(c) * v for c, v in zip(p["cost"], x)))


def judge(p):
    """What is wrong with the answer with presolve and the one without"""
    answers = [run(p, True), run(p, False)]
    values = [value(p, x) if status == "Optimal" else None
              for status, _, x in answers]
    sign = -1 if p["sense"] else 1
    found = []
    for (status, _, _), mine, other in zip(answers, values, values[::-1]):
        if other is None:
            found.append("")
        elif status == "Infeasible":
            found.append("false infeasible")
        elif mine is not None and sign * (mine - other) > 1e-5 * max(
                1, abs(other)):
            found.append("wrong value")
        else:
            found.append("")
    return answers, values, found


def issue_3274():
    """The first test of pull request 3276"""
    return {"sense": 0, "cost": [0, 1, 0, 0],
            "a": [[0, 1, -1, 0], [1, 0, 1, -1], [0, 0, -68, -1]],
            "lower": [-INF, -INF, 0, 0], "upper": [INF] * 4,
            "row_min": [0, 0, -12], "row_max": [INF, 0, INF],
            "integer": [True, True, False, True]}


def main():
    print("HiGHS", oracle.version())
    if sys.argv[1] == "known":
        cases = {"HiGHS issue 3274": issue_3274()}
        cases |= {
            "false infeasible, 3 variables": {
                "sense": 0, "cost": [0, 0, 0],
                "a": [[1, 3, 1], [0, 7, 9], [1, -9, 5]],
                "lower": [0, 5, -INF], "upper": [1, 6, INF],
                "row_min": [20, 79, -20], "row_max": [20, INF, INF],
                "integer": [True, True, False]},
            "wrong value, 4 variables": {
                "sense": 0, "cost": [0, 1, -1, 0],
                "a": [[1, 1, 0, 0], [7, 0, -1, 0], [1, 0, 1, -9]],
                "lower": [-INF, 0, -1, 0], "upper": [INF, INF, 0, 5],
                "row_min": [6, 37, -39], "row_max": [INF, INF, -39],
                "integer": [False, False, True, True]}}
        cases |= {f"mip feasible {seed}/{number}":
                  make("mip feasible", seed, number)
                  for seed, number in [
                      ("202", 1173), ("202", 11708), ("404", 79294),
                      ("404", 104900), ("404", 119787), ("404", 136259),
                      ("404", 140032), ("404", 165002)]}
        for name, p in cases.items():
            answers, values, found = judge(p)
            print(f"{name}: with presolve {answers[0][0]} {values[0]}, "
                  f"without {answers[1][0]} {values[1]}"
                  f" -> {found[0] or 'right'}")
        return
    seed, first, count = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
    counts, start = collections.Counter(), time.time()
    for kind in ("mip feasible", "mip random"):
        for number in range(first, first + count):
            p = make(kind, seed, number)
            answers, values, found = judge(p)
            counts["problems"] += 1
            for name, error in zip(("with presolve", "without"), found):
                if error:
                    counts[f"{name}: {error}"] += 1
                    print(f"WRONG {kind} {seed}/{number}, {name}: {error}, "
                          f"{[a[0] for a in answers]} {values}")
    print(", ".join(f"{k} {n}" for k, n in counts.items()),
          f"({time.time() - start:.0f} s)")


main()
