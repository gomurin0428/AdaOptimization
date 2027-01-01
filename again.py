"""again.py FOLDER: does solve_again give the right values with this HiGHS?"""
import random
import sys

sys.path.insert(0, sys.argv[1])
import oracle
import problems

print("HiGHS", oracle.version())
count = worst = 0
for kind in ("mip feasible", "mip random", "knapsack"):
    if kind not in problems.MIXED:
        continue
    for number in range(400):
        p = problems.MIXED[kind](random.Random(f"505/{kind}/{number}"))
        status, objective, _ = oracle.solve(p)
        if status != "optimal":
            continue
        again = oracle.solve_again(p)
        if again is None:
            print("no value:", kind, number)
            continue
        count += 1
        gap = abs(again - objective) / max(1.0, abs(objective))
        worst = max(worst, gap)
        if gap > 1e-6:
            print("another value:", kind, number, objective, again)
print(count, "problems solved again; greatest difference", worst)
