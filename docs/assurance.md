# What is proved, and what is not

AdaOptimization rests on three kinds of evidence, in this order:

1. **Proof.** GNATprove proves the contracts of all units in `src` for every input that meets the preconditions, at once for all sizes. It proves the code that runs, not a model of it.
2. **Checks of the built code.** Scripts look at the sources and the object code for what is no matter of proof: assumptions, heap, recursion, stack.
3. **Tests.** They run with every contract checked, and compare with HiGHS and with brute force. They are the only evidence for the C API, and for the few claims below that are marked "tested".

[proof-report.md](proof-report.md) has the results and how to repeat them.

## The claims

"Run-time errors" are index, range and overflow errors, divisions by zero, reads of uninitialized data and failed preconditions. No NaN and no infinity can occur, since no floating-point type here has them as values.

| Unit | Proved | Not proved |
|---|---|---|
| `Certificates` | No run-time errors. A check that says `True` is right: the condition holds in exact real arithmetic, whatever the rounding errors of the check itself were | That a check accepts every answer that is right. It says `False` where rounding leaves the matter open (tested: it accepts the answers of HiGHS) |
| `Spec.Lemmas`, `Spec.Flow.Lemmas` | The theorems in [formulations.md](formulations.md): what an accepted certificate says about *every* feasible point, and not only about those that the solver saw | |
| `Flow`, assignments | No run-time errors, termination. Every call ends with an assignment of least total cost and the prices that prove it | |
| `Flow`, networks | No run-time errors, termination. `Optimal_Verified` and `Infeasible_Verified` are right, exactly | That the search always gets to one of these two (tested; the other possibility would be `Numerical_Difficulties`, never a wrong answer) |
| `LP` | No run-time errors, termination after `Max_Iterations` pivots at the latest. Each verified status comes with a certificate that was accepted | That the method gets to an answer: `Iteration_Limit` and `Numerical_Difficulties` are possible |
| `QP` | The same | The same; and that `Q` is positive semidefinite, which is for the caller to ensure. Without it, `Optimal_Verified` only says that the KKT conditions hold |
| `MIP` | No run-time errors, termination after `Max_Solves` nodes at the latest, no access outside the node pool. The point in an answer has whole numbers where it must, exactly, satisfies the constraints within the primal tolerance, and has the objective value that the answer says; the gap between that and `Dual_Bound` is what the status says. A part of the search tree is only left out if a certificate for it was accepted | That the parts of the tree together are the whole problem, on which `Dual_Bound` and `Infeasible_Verified` rest (tested, against HiGHS and brute force) |
| `Sparse` | No run-time errors, termination. The dense matrix has the entries of the sparse one, and zeros everywhere else | |
| `Optimization_C` | Nothing: it is not SPARK. It checks and copies all input before the solvers see it (tested from C, C# and Python) | That pointers are valid and arrays as long as the caller says, which no library can check |

## What the proofs assume

- **No `pragma Assume`, no justified messages, no body outside SPARK in `src`** (the C API in `src/c_api` is apart). `tests/check_sources.py` fails if there is one.
- The tools are right: GNATprove with its provers (CVC5, Z3 and Alt-Ergo), and the GNAT compiler.
- The contracts of the few units of the GNAT runtime that the proofs use: `Ada.Numerics.Big_Numbers`, which only the proofs need, and the attributes `'Floor`, `'Ceiling` and `'Rounding`.
- Floating-point operations round as IEEE 754 says for 64-bit numbers, to nearest. This holds on x86-64 (SSE2) and 64-bit ARM. The project files switch the contraction of a product and a sum into one operation off (`-ffp-contract=off`); do not build the sources with `-ffast-math`, or for the x87 unit of a 32-bit x86.
- A caller outside SPARK passes valid values: a NaN that came into a variable by an unchecked conversion is not one. The C API checks this for its callers.

## Rounding errors

The solvers work in 64-bit floating point, and nothing is claimed about their intermediate results except that they stay in range. What counts is the check at the end:

- `Optimization.Linalg` computes sums of products together with a bound on their rounding error. That the exact value lies within the bound is proved, down to the single operation: `abs (rounded − exact) ≤ error (rounded)`.
- `Optimization.Certificates` compares using these bounds, on the safe side. So `True` is a statement about real numbers, without "up to rounding".
- The tolerances (1.0E-7 by default) are not there for the check, but for the solver: a point in floating point usually misses a bound by a rounding error.

A solver bug, or a rounding error that grows, can therefore make the status `Numerical_Difficulties`. It cannot make a wrong answer look verified.

## What runs in a normal build

The contracts are for the proofs. In a normal build, most of them are switched off (`contracts.adc`), so that they cost nothing. The preconditions of the public operations stay on in every build: they compare a few sizes, and raise `Assertion_Error` for a caller that is not proved itself and gets them wrong.

With `-XADAOPT_CONTRACT_CHECKS=all`, every contract runs, including those in exact arithmetic. The test suite is built this way.

## Memory and time

`tests/check_footprint.py` checks a build of the solvers under the restrictions in `tests/embedded.adc`, which the compiler enforces: no heap, no secondary stack, no recursion, no exception handlers, no tasking, no dispatching, no finalization, no elaboration code. It then reads the call graph and the object files:

- Every stack frame has a fixed size, and there is no recursion, so the stack that a call needs is known. The limit for every public operation is 4 KiB; the deepest one needs less than 2 KiB with GNAT 16.1 on x86-64. This does not depend on the size of the problem.
- The code needs `memcpy` and `memset`, the functions behind `'Floor`, `'Ceiling` and `'Rounding`, and the routine that reports a failed check. Nothing else of the runtime is used.

This is measured, not proved, and for one compiler and target; run the script for yours.

Every solver ends after a number of steps that the caller sets. The time of a step depends on the size of the problem only: for `n` variables and `m` rows, a pivot takes a number of operations in the order of `n · m`, and the check at the end one in the order of `n · m` (`n²` more for a quadratic program). This gives an upper bound for the time of a call, though not a tight one.

## Tests

- **Contracts at run time**: `tests/test_suite.adb` solves known, random and degenerate problems with every contract checked, and changes certificates in single places to see that the checker rejects them.
- **HiGHS**: `tests/differential` solves random problems of 16 kinds with this library and with HiGHS and compares status and objective value: with and without degeneracy, infeasible, unbounded, tied costs, integer variables, singular `Q`. The checker also has to accept the answers of HiGHS.
- **The C API** from C and C#, including wrong arguments and calls from several threads.
- **Mutation testing**: AdaMutant changes the code, the contracts and the ghost functions in thousands of single places. The tests or the proof have to notice. This also tests the definitions of the certificates: one that asks for too little no longer implies its theorem.
