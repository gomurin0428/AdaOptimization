# AdaOptimization

[![CI](https://github.com/gomurin0428/AdaOptimization/actions/workflows/ci.yml/badge.svg)](https://github.com/gomurin0428/AdaOptimization/actions/workflows/ci.yml)
[![Proof](https://github.com/gomurin0428/AdaOptimization/actions/workflows/proof.yml/badge.svg)](https://github.com/gomurin0428/AdaOptimization/actions/workflows/proof.yml)

**English** | [日本語](README.ja.md)

Optimization solvers in pure Ada 2022, for programs that have to trust the answer: assignments and network flows, linear programs, mixed-integer linear programs and convex quadratic programs.

- **No wrong "optimal".** Every verified answer comes with a certificate, such as dual prices or a Farkas proof, that a separate checker has accepted. GNATprove proves that the checker is right in exact real arithmetic, rounding errors included. If a variable lacks a bound, what it proves is true of your problem, or of one whose coefficients differ from yours by at most [one part in 10¹¹](docs/formulations.md#an-optimal-answer).
- **Proved free of run-time errors.** The solvers are SPARK, and GNATprove proves the code that runs: no overflow, no index out of range, no NaN, and an end after a number of steps that you set. There is no `pragma Assume` and no justified message.
- **Made to be stopped.** A solver can go on where the last call ended, so that your program can look at [a clock or a flag](#time-limits) in between. At the deadline, you have a point that satisfies the constraints, or know that there is none yet.
- **Made for devices.** No heap, no recursion, less than 4 KiB of stack for any problem size. You declare all memory, and an unlucky problem ends with a status, not with an exception.
- **No dependencies** but the GNAT runtime. A C API comes as a shared library.

AdaOptimization is meant for small and medium problems with dense matrices, up to some hundreds of variables, that a controller, an inspection machine or a scheduler solves again and again. For large sparse problems, use a solver such as [HiGHS](https://highs.dev), and let `Optimization.Certificates` check its answers if you like.

## What it solves

| Package | Problem | Method | A verified answer means |
|---|---|---|---|
| `Optimization.Flow` | Assignment, minimum-cost flow, transportation, in 64-bit integers | Successive shortest paths | No other solution is cheaper. Exact, without tolerances |
| `Optimization.LP` | Linear programs with bounds on variables and rows | Revised simplex, dual and primal | No feasible point is better by more than the gap (1.0E-7 by default); or there is none; or the objective improves without limit |
| `Optimization.MIP` | Linear programs with whole-number variables; builders for knapsack, lot assignment and cutting stock | Branch and bound over a node pool of fixed size | The same, with variables that are whole numbers exactly. A row of whole numbers only, such as the limit of a knapsack, [holds exactly](docs/formulations.md#mixed-integer-linear-programs-optimizationmip). That the search leaves nothing out is proved if every variable has two bounds, and tested for other problems |
| `Optimization.QP` | Convex quadratic programs, with warm starts for model predictive control | Primal active set | The KKT conditions hold, so that no feasible point is better by more than the gap |
| `Optimization.Certificates` | Answers of these or any other solvers | Arithmetic with proved error bounds | What the checker accepts is true |

[docs/formulations.md](docs/formulations.md) defines the problems, the signs of the dual values and what each status proves. [docs/assurance.md](docs/assurance.md) says what is proved, what is only tested, and what the proofs assume.

## Example

Maximize 3x₁ + 2x₂ + 4x₃ subject to x₁ + x₂ + 2x₃ ≤ 8, 2x₁ + 3x₃ ≤ 12 and x ≥ 0:

```ada
pragma Ada_2022;

with Ada.Text_IO;  use Ada.Text_IO;
with Optimization; use Optimization;
with Optimization.LP;

procedure Solve_LP_Example is
   Model  : constant LP.Dense_Problem (Num_Vars => 3, Num_Rows => 2) :=
     (Num_Vars => 3,
      Num_Rows => 2,
      Sense    => Minimize,
      Cost     => [-3.0, -2.0, -4.0],
      Lower    => [0.0, 0.0, 0.0],
      Upper    => [others => LP.Infinity_Bound],
      A        => [[1.0, 1.0, 2.0],
                   [2.0, 0.0, 3.0]],
      Row_Min  => [others => -LP.Infinity_Bound],
      Row_Max  => [8.0, 12.0]);

   Work   : LP.Workspace (Num_Vars => 3, Num_Rows => 2);
   Result : LP.Solve_Result (Num_Vars => 3, Num_Rows => 2);
begin
   LP.Solve (Model, Work, Result, Max_Iterations => 200);

   case Result.Status is
      when Optimal_Verified =>
         Put_Line ("Minimum:" & Result.Objective'Image);
      when Infeasible_Verified =>
         Put_Line ("Infeasible, proved by a Farkas certificate");
      when Unbounded_Verified =>
         Put_Line ("Unbounded, proved by a ray");
      when others =>
         Put_Line ("No verified answer: " & Result.Status'Image);
   end case;
end Solve_LP_Example;
```

It prints a minimum of −22 at x = (6, 2, 0). Dual values are in `Result.Row_Dual`.

There are complete programs in [examples](examples):

- [vision_head_assignment.adb](examples/vision_head_assignment.adb): which of 64 nozzles picks which of 64 parts, for the least total travel. Exact, in less than half a millisecond.
- [cutting_stock_1d.adb](examples/cutting_stock_1d.adb): cutting aluminium profiles with the least waste, saw kerf included.
- [actuator_mpc_step.adb](examples/actuator_mpc_step.adb): model predictive control of a linear axis with limits on force and speed, one quadratic program for each sampling instant.
- [orders_by_deadline.adb](examples/orders_by_deadline.adb): which orders to take, answered within 20 ms. Later, the same search goes on to the end.
- [benchmark.adb](examples/benchmark.adb): how long the solvers take, see [below](#how-fast).

`gprbuild -P optimization_examples.gpr` builds them into `build/bin`.

## Using it from Ada

With [Alire](https://alire.ada.dev), once version 0.1.0 is in its index:

```sh
alr with optimization
```

Without it, add `with "path/to/AdaOptimization/optimization.gpr";` to your project file. Your own project can be Ada 2012; the library's units switch to Ada 2022 by themselves.

GNAT 14.2 or later is needed, with a runtime that has `Ada.Numerics.Big_Numbers`, because the contracts are written with it. Your program only contains it if you compile with `-gnata`.

Every solver takes a problem, a workspace and a place for the answer, all declared by you with the size of the problem. On a small target, put them into static memory: nothing else is used but less than 4 KiB of stack.

If your own code is in SPARK, you can prove more with the answers: [tests/proof/callers.ads](tests/proof/callers.ads) shows what follows from each status, such as that no other point is better.

Preconditions, which compare the sizes, are checked in every build. `-XADAOPT_CONTRACT_CHECKS=all` also runs the other contracts, in exact arithmetic: useful in tests, and slow. Assertions of your own that call functions of `Optimization.Spec` need it too, if they are to run: the normal build of the library has no code for these functions, so that your program would not link. In the `alire.toml` of your project, it is

```toml
[gpr-set-externals]
ADAOPT_CONTRACT_CHECKS = "all"
```

## Time limits

Every solver but the one for assignments ends its work after the number of steps that you give it, and goes on from there in the next call. Look at the clock in between, and you have a time limit:

```ada
LP.Solve (Model, Work, Result, Max_Iterations => 100);
while LP.Is_Stopped (Work) and then Clock < Deadline loop
   LP.Continue (Model, Work, Result, Max_Iterations => 100);
end loop;
```

Instead of the clock, it can be a flag that another task sets. The library itself has no clock, no callback and no task. However the work is divided, the solver takes the same steps and finds the same answer, to the last bit.

If the time is over before the solver is done, this is what you have:

| Package | Status | What is in the answer |
|---|---|---|
| `Optimization.MIP` | `Feasible_Suboptimal` | The best point so far, and the proved bound: no other point is better than that |
| `Optimization.LP`, `Optimization.QP` | `Feasible_Suboptimal` | A point that satisfies the constraints, and its value. How far it is from the best one is not known |
| All of them | `Iteration_Limit` | There is no such point yet. A flow is only complete at the end |

A linear program with 300 variables and 200 rows, which takes 20 ms in one call, took 13 ms at most for a part of 100 steps, and 2.5 ms for one of 10. Parts of this size hardly cost any time of their own. In `Optimization.MIP`, limit both the nodes (`Max_Solves`) and the steps (`Max_Iterations`) of a part.

An assignment always runs to its end. Its time depends on the costs: for 256 × 256, it was 4 ms on average and 40 ms for the worst costs that we know of, and it grows with the third power of the size.

## Using it from C and other languages

`gprbuild -P optimization_c.gpr` puts the shared library `adaoptimization` into `build/c-lib`. It holds the Ada runtime that it needs. On a Mac with Apple silicon, add `--db src/c_api/gprconfig` to the command. The header is [ada_optimization.h](src/c_api/ada_optimization.h):

```c
#include <stdio.h>
#include "ada_optimization.h"

int main(void)
{
    const double cost[] = {-3.0, -2.0, -4.0};
    const double a[] = {1.0, 1.0, 2.0,
                        2.0, 0.0, 3.0};
    const double row_max[] = {8.0, 12.0};
    const adaopt_problem problem = {
        .num_vars = 3, .num_rows = 2,
        .cost = cost, .a = a, .row_max = row_max};
    unsigned char work[4096];  /* see adaopt_lp_workspace_size */
    double x[3];
    adaopt_solution solution = {.x = x};

    if (adaopt_lp_solve(&problem, 200, NULL, work, sizeof work, &solution)
            == ADAOPT_OK
        && solution.status == ADAOPT_OPTIMAL_VERIFIED)
        printf("%g at (%g, %g, %g)\n", solution.objective, x[0], x[1], x[2]);
    return 0;
}
```

```sh
cc example.c -Isrc/c_api -Lbuild/c-lib -ladaoptimization -o example
```

For a [time limit](#time-limits), go on as long as `can_continue` is 1:

```c
result = adaopt_lp_solve(&problem, 100, NULL, work, size, &solution);
while (result == ADAOPT_OK && solution.can_continue && !is_late())
    result = adaopt_lp_continue(&problem, 100, NULL, work, size, &solution);
```

Each call also reads the whole problem and the workspace, which takes as long as 2 to 10 steps. With parts of 100 steps, that hardly matters.

The library is called `libadaoptimization.so` on Linux, `.dylib` on macOS and `.dll` on Windows. When the program starts, the system has to find it: put it beside the program on Windows, or its folder into `LD_LIBRARY_PATH` on Linux or `DYLD_LIBRARY_PATH` on macOS. Visual C++ also needs an import library, which this command makes:

```bat
lib /def:src\c_api\adaoptimization.def /machine:x64 /out:adaoptimization.lib
```

The functions check their arguments (null pointers, sizes, NaN), allocate nothing and use no memory but what you pass to them, so that several threads can solve at the same time. For Python, [tests/differential/adaopt.py](tests/differential/adaopt.py) declares all the solvers, and for C#, [tests/csharp/AdaOptimization.cs](tests/csharp/AdaOptimization.cs) those for linear programs, quadratic programs and assignments.

## How fast

Averages over random problems, with the check of the certificates, on one core of an Intel Core i7-13700K (GNAT 16.1, `-O2`). [examples/benchmark.adb](examples/benchmark.adb) prints them for your machine.

| Problem | Size | Time | Again with other costs |
|---|---|---:|---:|
| Assignment | 16 × 16 | 0.008 ms | |
| | 64 × 64 | 0.16 ms | |
| | 256 × 256 | 3.6 ms | |
| Linear program | 10 variables, 10 rows | 0.010 ms | |
| | 50 variables, 30 rows | 0.24 ms | |
| | 100 variables, 100 rows | 2.3 ms | |
| | 300 variables, 200 rows | 22 ms | |
| Quadratic program | 10 variables, 10 rows | 0.035 ms | 0.014 ms |
| | 30 variables, 30 rows | 0.55 ms | 0.17 ms |
| | 100 variables, 50 rows | 7.5 ms | 2.5 ms |
| 0-1 knapsack | 20 items, 2 limits | 1.2 ms | |
| | 30 items, 5 limits | 13 ms | |
| | 40 items, 5 limits | 41 ms | |

Linear programs use sparse factors of the basis, so that a step takes much less time if most of the matrix is zero, as it is in most large problems. In these examples, 30 % of a linear program and all of a knapsack problem are not zero. For a quadratic program, the time of a step goes up with the product of variables and rows, and with the square of the number of variables.

## How it is checked

- **Proof**: GNATprove 16.1 proves every check, thousands of them. [docs/proof-report.md](docs/proof-report.md) has the details, and the [Proof workflow](.github/workflows/proof.yml) repeats the proof for every change.
- **Tests** on Linux, Windows and macOS: with every contract checked at run time, and on tens of thousands of random problems without.
- **Comparison with HiGHS**: thousands of random linear, mixed-integer and quadratic programs, assignments and flows, including degenerate, infeasible and unbounded ones.
- **Built code**: no heap, no secondary stack, no recursion, fixed stack frames.
- **Mutation testing** with [AdaMutant](https://github.com/gomurin0428/AdaMutant), on code and contracts.

`make test`, `make c-test`, `make diff-test`, `make check` and `make prove` run them; the [Makefile](Makefile) says what each one needs.

## Limits

- Dense matrices: memory is about 8 bytes for each pair of a row and a variable, a few times over. A linear program also takes 12 bytes for each pair of rows, and 2 KB for each row. `Optimization.Sparse` reads compressed columns, but makes them dense.
- The certificates of the floating-point solvers have tolerances. A point may violate a constraint by one part in 10⁷. If a variable has no bound, an answer is exact for your problem or for one that differs from it by at most one part in 10¹¹ in the coefficients. Badly scaled problems, with coefficients from 1.0E-6 to 1.0E+6 for example, can end with `Numerical_Difficulties`.
- Give a variable the bounds that it really has, or none. A bound that only means "none" does no harm if the other bound is near and the solutions do not reach that far. Otherwise, from about 1.0E6, the rounding errors in the proof can become so large that an answer cannot be verified. 1.0E20 or more counts as no bound.
- `Optimization.QP` relies on you for a positive semidefinite `Q`. It notices most others, but not all. If `Q` is almost flat in some direction and the variables lack bounds, the best point can lie very far out, with values of 1.0E7 and more. Such an answer often cannot be verified, and the status is `Numerical_Difficulties`.
- The search tree of `Optimization.MIP` can become large, as in any such solver. Set a [time limit](#time-limits), and use the best point and the bound that you get.
- The API can change before version 1.0.

## Related projects

[AdaSMB](https://github.com/gomurin0428/AdaSMB), an SMB client, and [AdaMachineVision](https://github.com/gomurin0428/AdaMachineVision), image processing, are made in the same way.

## License

[MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE), as you like.
