# Proof and test report

The results for version 0.1.0. [assurance.md](assurance.md) explains what they mean, and what they do not. The workflows [CI](https://github.com/gomurin0428/AdaOptimization/actions/workflows/ci.yml), [Proof](https://github.com/gomurin0428/AdaOptimization/actions/workflows/proof.yml) and [Mutation](https://github.com/gomurin0428/AdaOptimization/actions/workflows/mutation.yml) repeat all of this; the summary of each run has its own numbers.

## Proof

GNATprove 16.1.0 proves all 9,578 checks, with the provers CVC5 1.3.2, Z3 4.15.4 and Alt-Ergo 2.6.1. There is no `pragma Assume` and no justified message.

| Kind of check | Checks | By flow analysis | By the provers |
|---|---:|---:|---:|
| Data dependencies (`Global`) | 475 | 475 |  |
| Initialization | 287 | 287 |  |
| No aliasing of parameters | 38 | 38 |  |
| Run-time errors | 5,826 |  | 5,826 |
| Assertions and loop invariants | 635 |  | 635 |
| Contracts | 1,789 |  | 1,789 |
| Termination | 528 | 490 | 38 |
| Total | 9,578 | 1,290 | 8,288 |

The next table shows how hard the proofs are. The provers work on a goal at the same time, and the first one that proves it ends the work of the others. "Steps" are each prover's own measure and do not compare between provers.

| Unit | Checks | Most steps for a goal | Longest time for a goal | All provers together |
|---|---:|---:|---:|---:|
| `callers` | 602 | 178,566 (Alt-Ergo) | 13.5 s (CVC5) | 1,161 s |
| `optimization-certificates` | 729 | 101,997 (Alt-Ergo) | 53.3 s (CVC5) | 7,005 s |
| `optimization-flow` | 1,018 | 3,148 (CVC5) | 2.2 s (CVC5) | 2,627 s |
| `optimization-linalg` | 242 | 131,737 (Alt-Ergo) | 12.3 s (Alt-Ergo) | 405 s |
| `optimization-lp` | 102 | 34,204 (CVC5) | 5.8 s (Z3) | 898 s |
| `optimization-mip` | 1,333 | 119,211 (Alt-Ergo) | 55.0 s (CVC5) | 8,024 s |
| `optimization-qp` | 884 | 73,407 (CVC5) | 51.3 s (CVC5) | 10,984 s |
| `optimization-sparse` | 102 | 3,214 (Alt-Ergo) | 0.5 s (Alt-Ergo) | 158 s |
| `optimization-spec-flow-lemmas` | 502 | 86,495 (Alt-Ergo) | 0.9 s (Alt-Ergo) | 544 s |
| `optimization-spec-flow` | 155 | 1 (Z3) | 0.1 s (CVC5) | 28 s |
| `optimization-spec-lemmas` | 1,791 | 591,908 (Alt-Ergo) | 19.6 s (CVC5) | 7,805 s |
| `optimization-spec-mixed-lemmas` | 697 | 78,663 (Alt-Ergo) | 14.4 s (CVC5) | 1,749 s |
| `optimization-spec-mixed` | 55 | 1 (Z3) | 0.1 s (CVC5) | 10 s |
| `optimization-spec` | 517 | 1,058 (CVC5) | 0.2 s (CVC5) | 128 s |
| `optimization-tableau` | 771 | 69,913 (Alt-Ergo) | 23.7 s (Z3) | 2,441 s |
| `optimization-types` | 78 | 1 (Z3) | 0.1 s (CVC5) | 30 s |
| Total | 9,578 |  |  | 43,997 s |

`optimization-tableau`, `optimization-linalg` and the units under `optimization-spec` are internal: the simplex tableau, sums of products with error bounds, and the exact definitions with their theorems. `callers` is not part of the library: it proves that the contracts promise enough ([assurance.md](assurance.md#from-an-answer-to-what-it-means)).

### How to repeat it

```sh
make prove PROOF_JOBS=18
```

This took 64 minutes on a PC with 24 hardware threads. The command always starts from nothing. With `PROOF_CACHE=<folder>`, GNATprove keeps the results of the provers there, and proves only what has changed the next time.

The limits for a goal are 1,000,000 steps and 180 seconds (`PROOF_STEPS` and `PROOF_TIMEOUT` in the [Makefile](../Makefile)). They replace the ones of `--level=2`, whose strategy is used as it is. If a goal fails on a slow or busy machine, raise the time first.

## Stack and heap

The deepest chain of calls below each public operation, in bytes of stack, from `make footprint` with GNAT 16.1 at `-O2` on x86-64. The sizes do not depend on the problem.

| Package | Deepest chain of calls | Stack |
| --- | --- | ---: |
| `Optimization.Certificates` | Certify → Verify_Qp_Optimal → Bound_Qp → Has_Sign → Add_Column_Size → Add_Product | 1,296 bytes |
| `Optimization.Flow` | Solve → Check_Least → Get_Balance | 672 bytes |
| `Optimization.LP` | Solve_Again → Continue → Certify → Verify_Lp_Optimal → Bound_Lp → Has_Sign → Add_Column_Size → Add_Product | 1,440 bytes |
| `Optimization.MIP` | Solve → Solve_Again → Continue → Certify → Verify_Lp_Optimal → Bound_Lp → Has_Sign → Add_Column_Size → Add_Product | 1,968 bytes |
| `Optimization.QP` | Solve_Again → Continue → Certify → Verify_Qp_Optimal → Bound_Qp → Has_Sign → Add_Column_Size → Add_Product | 1,968 bytes |
| `Optimization.Sparse` | Unpack | 176 bytes |

The same build shows that there is no heap, no secondary stack and no recursion.

## Tests

The same tests are built twice: with every contract checked at run time, those in exact arithmetic included, and as an application gets the library, for many more random problems.

| Group | What | Checks, with every contract | Checks, without | Failures |
|---|---|---:|---:|---:|
| `contracts` | The contracts themselves: sizes that do not fit are refused one by one, initial values, small examples of the definitions | 620 |  | 0 |
| `certificates` | The checker: accepted and rejected certificates, rounding at the limits, changes in single places; sums of products against exact arithmetic | 1,375 | 212,035 | 0 |
| `flow` | Assignments, networks and transportation against brute force and exact certificates | 2,973 | 321,472 | 0 |
| `lp` | Known, random, degenerate, infeasible, unbounded and badly scaled programs; small tolerances; sparse matrices | 372 | 700,398 | 0 |
| `mip` | Knapsack, lot assignment and cutting stock against brute force; limits of nodes and steps | 301 | 878,523 | 0 |
| `qp` | Known and random programs, almost flat and nonconvex objectives, warm starts, model predictive control | 219 | 663,411 | 0 |
| `c_api` | The C API: results, null pointers, sizes, NaN and infinities, workspaces that are too small or have changed | 2,241 | 2,241 | 0 |

A call of a solver counts as one check or a few, whatever the number of contracts that ran in it. CI runs both on Linux, Windows and macOS with GNAT 16.1, and on Linux with GNAT 14.2, the oldest compiler that the library supports. A program in C# calls the C API as well, also from several threads.

## Comparison with HiGHS

Random problems, solved through the C API and by HiGHS 1.12.0: 320,000 in this run. The status has to be the same, and the objective value too, within 1.0E-6 (exactly, for assignments and flows). "Results" counts the answers and the steps that they took.

| Kind | Problems | Results | Failures |
|---|---:|---|---:|
| random | 20,000 | HiGHS answers certified 3110, infeasible 12347, optimal 3110, pivots 75185, unbounded 4543 | 0 |
| feasible | 20,000 | HiGHS answers certified 20000, optimal 20000, pivots 398319 | 0 |
| scaled | 20,000 | HiGHS answers certified 20000, optimal 20000, pivots 145341 | 0 |
| degenerate | 20,000 | HiGHS answers certified 20000, optimal 20000, pivots 278710 | 0 |
| dense | 20,000 | HiGHS answers certified 19950, optimal 20000, pivots 2335126 | 0 |
| infeasible | 20,000 | infeasible 20000, pivots 114161 | 0 |
| unbounded | 20,000 | pivots 90766, unbounded 20000 | 0 |
| mip random | 20,000 | HiGHS missed a ray 3, infeasible 14277, nodes 146942, optimal 4509, unbounded 1214 | 0 |
| mip feasible | 20,000 | HiGHS solved it again 1, infeasible 2428, nodes 147251, optimal 17299, unbounded 273 | 0 |
| mip knapsack | 20,000 | nodes 672381, optimal 20000 | 0 |
| qp convex | 20,000 | HiGHS gave up 30, HiGHS too high 4, optimal 19477, steps 166644, steps from another answer 8366, unbounded 523 | 0 |
| qp random | 20,000 | HiGHS crashed 2, HiGHS gave up 385, HiGHS too high 83, infeasible 12473, optimal 6150, steps 82420, steps from another answer 5733, unbounded 1377 | 0 |
| qp least squares | 20,000 | HiGHS gave up 150, HiGHS too high 39, optimal 20000, steps 470407, steps from another answer 18201 | 0 |
| assignment | 20,000 | optimal 20000 | 0 |
| flow | 20,000 | infeasible 13227, optimal 6773, paths 79568 | 0 |
| transportation | 20,000 | infeasible 1440, optimal 18560 | 0 |

The certificate checker also gets the answers of HiGHS to the linear programs ("HiGHS answers certified"). It refuses the few in which a dual value is wrong by more than the default `Rounding` tolerance of 1.0E-11 allows; HiGHS itself works with 1.0E-7.

HiGHS does not settle every problem. "Gave up" counts the quadratic programs that it does not solve in two attempts of two seconds, and "too high" those where it stops at a value above that of a point which is feasible in rational arithmetic. "Missed a ray" is an unbounded program for which it names a best point. The answers of this library to all of these pass every other check.

HiGHS 1.12 comes with SciPy. In rare cases its quadratic solver writes outside its own memory ("crashed"), so the comparison gives it a process of its own. The presolve of HiGHS can lose the best point of a mixed-integer program (1.12), or call a small one infeasible that is not (1.16.1, which CI uses), so HiGHS solves such a problem again without presolve. It also takes a number within 1.0E-6 of a whole one for whole, which can make its value a little too good: if the values differ, its whole numbers are rounded before it solves the rest ("solved it again").

`make diff-test DIFF_COUNT=<problems of each kind> DIFF_SEED=<number>` repeats it with other problems.

