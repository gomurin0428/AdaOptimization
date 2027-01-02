# What is proved, and what is not

AdaOptimization rests on three kinds of evidence, in this order:

1. **Proof.** GNATprove proves the contracts of all units in `src` for every input that meets the preconditions, at once for all sizes. It proves the code that runs, not a model of it.
2. **Checks of the built code.** Scripts look at the sources and the object code for what is no matter of proof: assumptions, heap, recursion, stack.
3. **Tests.** They run with the contracts checked, and compare with HiGHS and with brute force. They are the only evidence for the C API, and for the few claims below that are marked "tested".

[proof-report.md](proof-report.md) has the results and how to repeat them.

## The claims

"Run-time errors" are index, range and overflow errors, divisions by zero, reads of uninitialized data and failed preconditions. No NaN and no infinity can occur, since no floating-point type here has them as values.

Every call ends: each package has the aspect `Always_Terminates`, so GNATprove proves it for every subprogram and every loop.

| Unit | Proved | Not proved |
|---|---|---|
| `Certificates` | No run-time errors. A check that says `True` is right: the condition in [optimization-spec.ads](../src/optimization-spec.ads) holds in exact real arithmetic, whatever the rounding errors of the check itself were | That a check accepts every answer that is right. It says `False` where rounding leaves the matter open (tested: it accepts the answers of HiGHS, a few of them only with a wider `Rounding` tolerance) |
| `Spec.Lemmas`, `Spec.Flow.Lemmas` | The theorems in [formulations.md](formulations.md): what an accepted certificate says about *every* feasible point, and not only about those that the solver saw | |
| `Flow`, assignments | No run-time errors. Every call ends with an assignment of least total cost and the prices that prove it | |
| `Flow`, networks | No run-time errors, and an end after `Max_Augmentations` paths at the latest. `Optimal_Verified` and `Infeasible_Verified` are right, exactly. The network for a transportation problem has the arcs, costs, supplies and demands that it should have | That the search always gets to one of these two if the limit allows it (tested; the other possibility would be `Numerical_Difficulties`, never a wrong answer) |
| `LP` | No run-time errors, and an end after `Max_Iterations` pivots at the latest. Each verified status comes with a certificate that was accepted, and `Feasible_Suboptimal` with a point that was checked | That the method gets to an answer: `Numerical_Difficulties` is possible |
| `QP` | The same | The same; and that `Q` is positive semidefinite, which is for the caller to ensure. Without it, `Optimal_Verified` only says that the KKT conditions hold |
| `MIP` | No run-time errors, an end after `Max_Solves` nodes or `Max_Iterations` pivots at the latest, no access outside the node pool. The point in an answer has whole numbers where it must, exactly, satisfies the constraints within the primal tolerance (rows of whole numbers [more closely](formulations.md#mixed-integer-linear-programs-optimizationmip)), and has the objective value that the answer says; the gap between that and `Dual_Bound` is what the status says. If every variable has two bounds, as integer variables always have, nothing is lost in the search: no solution is better than `Dual_Bound`, also when the search was cut short or made in several calls, and an `Infeasible_Verified` problem has none. The builders make the problems that their descriptions say | That the search comes to an end before one of its limits. With a continuous variable that lacks a bound, that nothing is lost: every bound and every proof that a node is empty is a certificate that was accepted, and that the nodes together are the whole problem is tested, against HiGHS and brute force. So is that `Make_Patterns` finds every pattern |
| `Sparse` | No run-time errors. The dense matrix has the entries of the sparse one, and zeros everywhere else | |
| `Optimization_C` | Nothing: it is not SPARK. It checks and copies all input before the solvers see it, and uses what a workspace holds only if a hash says that nothing in it has changed since the last call (tested from C, C# and Python) | That pointers are valid and arrays as long as the caller says, which no library can check |

The same is proved for `Continue`. In `MIP`, what it says about all solutions is proved for a workspace that is as the last call with the same problem left it. That a solve in parts takes the same steps as one in a single call, and ends with the same answer, is tested: to the last bit, for tens of thousands of problems.

### From an answer to what it means

A contract can be proved and still promise too little. So [tests/proof/callers.ads](../tests/proof/callers.ads) calls every operation as an application would, and states what the answer means for the problem itself. After `LP.Solve` with `Optimal_Verified`, for example: `X` satisfies the constraints, and no point that does so exactly is better by more than twice the gap. After `Infeasible_Verified`, no point satisfies them. GNATprove proves these statements from nothing but the contracts and the theorems, for any point that the answer is compared with. An application in SPARK can take the same steps.

## What the proofs assume

- **No `pragma Assume`, no justified messages, no body outside SPARK in `src`** (the C API in `src/c_api` is apart). `tests/check_sources.py` fails if there is one.
- The tools are right: GNATprove with its provers (CVC5, Z3 and Alt-Ergo), and the GNAT compiler.
- The contracts of the few units of the GNAT runtime that the proofs use: `Ada.Numerics.Big_Numbers`, which only the proofs need, and the attributes `'Floor`, `'Ceiling` and `'Rounding`.
- GNATprove takes a `for all` over a type with GNAT's aspect `Iterable` as a statement about every value of its cursor type, as its user's guide says. The contract of `MIP.Solve` speaks of all points in this way ([optimization-spec-mixed.ads](../src/optimization-spec-mixed.ads)).
- Floating-point operations round as IEEE 754 says for 64-bit numbers, to nearest. This holds on x86-64 (SSE2) and 64-bit ARM. The project files switch the contraction of a product and a sum into one operation off (`-ffp-contract=off`); do not build the sources with `-ffast-math`, or for the x87 unit of a 32-bit x86. The processor must also be in its usual state, in which it rounds to nearest and does not take very small numbers for zero. Other parts of a process can change that: a C program that is linked with `-ffast-math` does.
- A caller outside SPARK passes valid values: a NaN that came into a variable by an unchecked conversion is not one. Nothing is claimed for it; where it was tried, it ended in `Constraint_Error` or `Invalid_Model`. The C API checks this for its callers.

## Rounding errors

The solvers work in 64-bit floating point, and nothing is claimed about their intermediate results except that they stay in range. What counts is the check at the end:

- `Optimization.Linalg` computes sums of products together with a bound on their rounding error. That the exact value lies within the bound is proved, down to the single operation: `abs (rounded − exact) ≤ error (rounded)`.
- `Optimization.Certificates` compares using these bounds, on the safe side. So `True` is a statement about real numbers, without "up to rounding".
- The tolerances are not there for the check, but for the solver: a point in floating point usually misses a bound by a rounding error, and a reduced cost that should be zero is not. [formulations.md](formulations.md) says what each of them means for an answer.

A solver bug, or a rounding error that grows, can therefore make the status `Numerical_Difficulties`. It cannot make a wrong answer look verified. The only exception is `MIP` with a continuous variable that lacks a bound: there, a bug in the bookkeeping of the search tree could make `Dual_Bound` or `Infeasible_Verified` wrong.

## What runs in a normal build

The contracts are for the proofs. In a normal build, most of them are switched off (`contracts.adc`), so that they cost nothing. The preconditions of the public operations stay on in every build: they compare a few sizes, and raise `Assertion_Error` for a caller that is not proved itself and gets them wrong.

With `-XADAOPT_CONTRACT_CHECKS=all`, the others run too, in exact arithmetic where they need it. One of the two test programs is built this way. Two kinds stay off. One is what only helps the provers: the lemmas, the steps that lead to them, and the postconditions of `Linalg` about each rounding error. The other is the statement of `MIP.Solve` about all points, which no program could try out.

## Memory and time

`tests/check_footprint.py` checks a build of the solvers under the restrictions in `tests/embedded.adc`, which the compiler enforces: no heap, no secondary stack, no recursion, no exception handlers, no tasking, no dispatching, no finalization, no elaboration code. It then reads the call graph and the object files:

- Every stack frame has a fixed size, and there is no recursion, so the stack that a call needs is known. The limit for every public operation is 4 KiB; with GNAT 16.1 on x86-64, those of `MIP` need 3.2 KiB at most, and the others 2.3 KiB. This does not depend on the size of the problem.
- The code needs `memcpy` and `memset`, the functions behind `'Floor`, `'Ceiling` and `'Rounding`, and the routine that reports a failed check. Nothing else of the runtime is used.

This is measured, not proved, and for one compiler and target; run the script for yours.

The contracts are written with `Ada.Numerics.Big_Numbers`, so the runtime must have these packages for the compiler to read, although the solvers do not contain them. A program that is compiled with `-gnata` does contain them, and so does the shared library for C: with them comes code that uses the heap and finalization, which the solvers do not call.

Every solver ends after a number of steps that the caller sets, but for the one for assignments, which takes one step for each row. The time of a step has a bound that depends on the size of the problem only: for `n` variables and `m` rows, a pivot takes a number of operations in the order of `n · m` at most, and the check at the end one in the order of `n · m` (`n²` more for a quadratic program). In a linear program, a pivot takes up to `m²` operations more, and the factors of the basis, which are computed again after 64 pivots at the latest, take up to `m³`; both are far less if most of the matrix is zero. In a quadratic program, a step takes up to `n²` operations more, and after a pivot up to `n³`, for the factors of the curvature in the variables that are not at a bound. This gives an upper bound for the time of a call, though not a tight one. For a time limit, the caller looks at a clock between two calls: `Continue` goes on where the last one ended.

## Tests

- **Known answers**: `tests/test_suite.adb` solves examples and tens of thousands of random problems, small and degenerate ones, infeasible and unbounded ones, and ones with numbers of very different sizes. Most of them are built around their answer; the others are compared with another method, for example with trying every whole number. On three of them, the simplex method would go round in circles without the rule that prevents this, or with only half of it. Problems with numbers from the smallest to the largest that the types allow are too hard for most answers; with them, the suite checks that nothing overflows. The suite also changes certificates in single places to see that the checker rejects them, and it fails if the solvers need more steps, or leave more problems without an answer, than today.
- **Contracts at run time**: the same tests run with every contract checked, in exact arithmetic, on fewer problems.
- **The contracts themselves**: every public operation is called with sizes that do not fit, one after the other, and has to refuse each of them, also in the normal build. That the postconditions promise enough is a matter of proof, see [above](#from-an-answer-to-what-it-means).
- **HiGHS**: `tests/differential` solves random problems of 17 kinds with this library and with HiGHS and compares status and objective value: with and without degeneracy, infeasible, unbounded, tied costs, integer variables, singular `Q`, linear systems to control. The checker also gets the answers of HiGHS to the linear programs and has to accept all of them, a few with the tolerance that HiGHS itself works with.
- **The C API** from C and C#, including wrong arguments and calls from several threads.
- **Mutation testing**: AdaMutant changes the code, the contracts and the ghost functions in thousands of single places. The tests or the proof have to notice. This also tests the definitions of the certificates: one that asks for too little no longer implies its theorem.
