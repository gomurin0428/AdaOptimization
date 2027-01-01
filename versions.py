"""The status and value, with and without presolve, of the problems that the
HiGHS in SciPy 1.18 gets wrong for another reason than issue 3274"""
import random

import oracle
import problems

CASES = [("mip feasible", "404", 136259, "optimal 1"),
         ("mip feasible", "404", 165002, "optimal -265"),
         ("mip feasible", "808", 73258, "optimal -70.21875")]
CASES += [("mip random", "808", number, "unbounded")
          for number in (17523, 22889, 57924, 68884, 76984, 81706)]

print("HiGHS", oracle.version())
for kind, seed, number, right in CASES:
    p = problems.MIXED[kind](random.Random(f"{seed}/{kind}/{number}"))
    answers = []
    for presolve in (True, False):
        highs = oracle._run(p, presolve)
        status = str(highs.getModelStatus()).split(".k")[-1]
        answers.append(status if status != "Optimal"
                       else f"{status} {highs.getObjectiveValue():.6g}")
    print(f"  {kind} {seed}/{number}, right: {right}; default: {answers[0]}; "
          f"without presolve: {answers[1]}")
