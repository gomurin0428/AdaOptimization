# Proof and test report

The results for version 0.1.0. [assurance.md](assurance.md) explains what they mean, and what they do not. The workflows [CI](https://github.com/gomurin0428/AdaOptimization/actions/workflows/ci.yml), [Proof](https://github.com/gomurin0428/AdaOptimization/actions/workflows/proof.yml) and [Mutation](https://github.com/gomurin0428/AdaOptimization/actions/workflows/mutation.yml) repeat all of this; the summary of each run has its own numbers.

## Proof

GNATprove 16.1.0 proves all 6,969 checks, with the provers CVC5 1.3.2, Z3 4.15.4 and Alt-Ergo 2.6.1. There is no `pragma Assume` and no justified message.

| Kind of check | Checks | By flow analysis | By the provers |
|---|---:|---:|---:|
| Data dependencies (`Global`) | 326 | 326 |  |
| Initialization | 244 | 244 |  |
| No aliasing of parameters | 25 | 25 |  |
| Run-time errors | 4,436 |  | 4,436 |
| Assertions and loop invariants | 533 |  | 533 |
| Contracts | 1,192 |  | 1,192 |
| Termination | 213 | 183 | 30 |
| Total | 6,969 | 778 | 6,191 |

The next table shows how hard the proofs are. The provers work on a goal at the same time, and the first one that proves it ends the work of the others. "Steps" are each prover's own measure and do not compare between provers.

| Unit | Checks | Most steps for a goal | Longest time for a goal | All provers together |
|---|---:|---:|---:|---:|
| `optimization-certificates` | 627 | 172,012 (Alt-Ergo) | 24.0 s (Alt-Ergo) | 2,168 s |
| `optimization-flow` | 1,014 | 2,207 (Alt-Ergo) | 1.1 s (CVC5) | 2,779 s |
| `optimization-linalg` | 233 | 131,737 (Alt-Ergo) | 11.8 s (Alt-Ergo) | 249 s |
| `optimization-lp` | 93 | 22,267 (CVC5) | 4.3 s (Z3) | 693 s |
| `optimization-mip` | 770 | 183,645 (Alt-Ergo) | 30.7 s (Alt-Ergo) | 4,324 s |
| `optimization-qp` | 802 | 145,335 (Alt-Ergo) | 24.4 s (Alt-Ergo) | 8,265 s |
| `optimization-sparse` | 128 | 3,376 (Alt-Ergo) | 0.4 s (Z3) | 162 s |
| `optimization-spec-flow-lemmas` | 492 | 86,495 (Alt-Ergo) | 0.9 s (Alt-Ergo) | 421 s |
| `optimization-spec-flow` | 155 | 1 (Z3) | 0.1 s (CVC5) | 23 s |
| `optimization-spec-lemmas` | 1,535 | 85,941 (Alt-Ergo) | 8.1 s (CVC5) | 4,078 s |
| `optimization-spec` | 390 | 519 (CVC5) | 0.2 s (Z3) | 61 s |
| `optimization-tableau` | 655 | 115,725 (Alt-Ergo) | 15.7 s (CVC5) | 1,659 s |
| `optimization-types` | 75 | 1 (Z3) | 0.1 s (CVC5) | 19 s |
| Total | 6,969 |  |  | 24,902 s |

`optimization-tableau`, `optimization-linalg` and the units under `optimization-spec` are internal: the simplex tableau, sums of products with error bounds, and the exact definitions with their theorems.

### How to repeat it

```sh
make prove PROOF_JOBS=12
```

This took 44 minutes on a PC with 24 hardware threads. The command always starts from nothing. With `PROOF_CACHE=<folder>`, GNATprove keeps the results of the provers there, and proves only what has changed the next time.

The limits for a goal are 1,000,000 steps and 180 seconds (`PROOF_STEPS` and `PROOF_TIMEOUT` in the [Makefile](../Makefile)). They replace the ones of `--level=2`, whose strategy is used as it is. If a goal fails on a slow or busy machine, raise the time first.

## Stack and heap

The deepest chain of calls below each public operation, in bytes of stack, from `make footprint` with GNAT 16.1 at `-O2` on x86-64. The sizes do not depend on the problem.

| Package | Deepest chain of calls | Stack |
| --- | --- | ---: |
| `Optimization.Certificates` | Certify → Verify_Qp_Optimal → Bound_Qp → Add_Rows → Add_Bound_Term → Widen | 1,216 bytes |
| `Optimization.Flow` | Solve → Check_Least → Get_Balance | 656 bytes |
| `Optimization.LP` | Solve_Again → Continue → Certify → Verify_Lp_Optimal → Bound_Lp → Add_Rows → Add_Bound_Term → Widen | 1,360 bytes |
| `Optimization.MIP` | Solve → Solve_Again → Continue → Certify → Verify_Lp_Optimal → Bound_Lp → Add_Rows → Add_Bound_Term → Widen | 1,856 bytes |
| `Optimization.QP` | Solve_Again → Continue → Certify → Verify_Qp_Optimal → Bound_Qp → Add_Rows → Add_Bound_Term → Widen | 1,888 bytes |
| `Optimization.Sparse` | Unpack | 176 bytes |

The same build shows that there is no heap, no secondary stack and no recursion.

## Tests

With every contract checked at run time, those in exact arithmetic included:

| Group | What | Checks | Failures |
|---|---|---:|---:|
| `certificates` | The checker: accepted and rejected certificates, rounding at the limits, changes in single places; sums of products against exact arithmetic | 4,105 | 0 |
| `flow` | Assignments, networks and transportation against brute force and exact certificates | 2,716 | 0 |
| `lp` | Known, random, degenerate, infeasible and unbounded programs; sparse matrices | 1,157 | 0 |
| `mip` | Knapsack, lot assignment and cutting stock against brute force; limits of nodes and steps | 436 | 0 |
| `qp` | Known and random programs, warm starts, model predictive control | 490 | 0 |
| `c_api` | The C API: results, null pointers, sizes, NaN and infinities, workspaces that are too small | 163 | 0 |

A call of a solver counts as one check or a few, whatever the number of contracts that ran in it. CI runs them on Linux, Windows and macOS with GNAT 16.1, and on Linux with GNAT 14.2, the oldest compiler that the library supports. A program in C# calls the C API as well, also from several threads.

## Comparison with HiGHS

Random problems, solved through the C API and by HiGHS 1.12.0: 32,000 in this run. The status has to be the same, and the objective value too, within 1.0E-6 (exactly, for assignments and flows). "Results" counts the answers and the steps that they took.

| Kind | Problems | Results | Failures |
|---|---:|---|---:|
| random | 2,000 | HiGHS answers certified 328, infeasible 1254, optimal 328, pivots 6886, unbounded 418 | 0 |
| feasible | 2,000 | HiGHS answers certified 2000, optimal 2000, pivots 39965 | 0 |
| scaled | 2,000 | HiGHS answers certified 2000, optimal 2000, pivots 14709 | 0 |
| degenerate | 2,000 | HiGHS answers certified 2000, optimal 2000, pivots 28205 | 0 |
| dense | 2,000 | HiGHS answers certified 2000, optimal 2000, pivots 225527 | 0 |
| infeasible | 2,000 | infeasible 2000, pivots 11203 | 0 |
| unbounded | 2,000 | pivots 6962, unbounded 2000 | 0 |
| mip random | 2,000 | infeasible 1415, nodes 12722, optimal 466, unbounded 119 | 0 |
| mip feasible | 2,000 | infeasible 238, nodes 14380, optimal 1724, unbounded 38 | 0 |
| mip knapsack | 2,000 | nodes 66935, optimal 2000 | 0 |
| qp convex | 2,000 | HiGHS gave up 3, optimal 1938, steps 16665, steps from another answer 868, unbounded 62 | 0 |
| qp random | 2,000 | HiGHS crashed 4, HiGHS gave up 39, HiGHS too high 5, infeasible 1253, optimal 611, steps 8113, steps from another answer 569, unbounded 136 | 0 |
| qp least squares | 2,000 | HiGHS gave up 16, HiGHS too high 3, optimal 2000, steps 46830, steps from another answer 1826 | 0 |
| assignment | 2,000 | optimal 2000 | 0 |
| flow | 2,000 | infeasible 1320, optimal 680, paths 7811 | 0 |
| transportation | 2,000 | infeasible 155, optimal 1845 | 0 |

The certificate checker also gets the answers of HiGHS to the linear programs, and accepts every one ("HiGHS answers certified").

HiGHS does not settle every quadratic program. "Gave up" counts those that it does not solve in two attempts of two seconds, and "too high" those where it stops at a value above that of a point which is feasible in rational arithmetic. "Crashed" is about the quadratic solver of HiGHS 1.12: in a few small problems it writes outside its own memory and takes its process down, so the comparison gives it a process of its own. HiGHS 1.16.1, which CI uses, does not do this. The answers of this library to all of these pass every other check.

`make diff-test DIFF_COUNT=<problems of each kind> DIFF_SEED=<number>` repeats it with other problems.

