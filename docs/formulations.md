# Problems, signs and certificates

This document defines what the solvers solve, what the numbers in an answer mean, and what each verified status proves. The same definitions, in exact arithmetic and readable by GNATprove, are in [optimization-spec.ads](../src/optimization-spec.ads), [optimization-spec-mixed.ads](../src/optimization-spec-mixed.ads) and [optimization-spec-flow.ads](../src/optimization-spec-flow.ads); the theorems at the end of each section are proved in [optimization-spec-lemmas.ads](../src/optimization-spec-lemmas.ads) and [optimization-spec-flow-lemmas.ads](../src/optimization-spec-flow-lemmas.ads). [assurance.md](assurance.md) says what the proofs cover.

## Linear programs (`Optimization.LP`)

Minimize or maximize `Cost · x` subject to

```
Row_Min ≤ A x ≤ Row_Max
Lower   ≤   x ≤ Upper
```

- A bound of `Infinity_Bound` (1.0E20) or more in size is absent. `Row_Min (I) = Row_Max (I)` makes an equation.
- A problem that is only declared has variables of zero or more, no costs, and rows without bounds.
- Coefficients are at most 1.0E15 in size. NaN and infinities are not values of the types.
- A lower bound above its upper bound makes the status `Invalid_Model`.

### Tolerances

| Component | Default | Meaning |
|---|---|---|
| `Primal` | 1.0E-7 | How far a point may violate a bound `b` of a variable or a row: `Primal · max (1, abs b)` |
| `Gap` | 1.0E-7 | How far apart the objective value and its proved bound may be: `Gap · max (1, abs Objective)`. `Objective` may be as far from the exact value at `X` |
| `Rounding` | 1.0E-11 | What counts as a rounding error in a sum: `Rounding` times the sizes of its terms, added up. Only the proofs about variables that lack a bound need it, and the [rows of whole numbers](#mixed-integer-linear-programs-optimizationmip) in a mixed-integer program |

Each can be from 1.0E-14 to 1.0E-2. A check compares with these limits after adding a bound on its own rounding errors, so an answer that a check accepts is within them exactly.

`Rounding` is not the tolerance for dual values that other solvers have. It is small because it is not for the solver's convenience: it says how much your problem may differ from the one that the proof is about, see below. Leave it as it is for the answers of these solvers. The answers of others can need as much as the tolerance they were computed with.

### An optimal answer

`X` is the point, `Objective` its value, `Row_Dual` the multipliers of the rows, and `Dual_Bound` a value that no feasible point beats.

`Row_Dual (I)` is the rate at which the best objective value changes with the bound that row `I` is held at; it is zero for a row that is held at neither bound. This is the usual convention of LP solvers, and holds for both senses:

| | Row held at `Row_Min` | Row held at `Row_Max` |
|---|---|---|
| Minimize | ≥ 0 | ≤ 0 |
| Maximize | ≤ 0 | ≥ 0 |

For a minimization with multipliers `y`, the reduced costs are `d = Cost − Aᵀ y`, and the dual bound is

```
Σ_i term (y_i, Row_Min_i, Row_Max_i) + Σ_j term (d_j, Lower_j, Upper_j)
term (d, l, u) = d · l  if d ≥ 0
                 d · u  if d < 0
```

A term that needs an absent bound counts as zero. For a row, its multiplier must not have that sign at all. For a variable, `d_j` may have it by up to `Rounding · s_j`, where `s_j = abs Cost_j + Σ_i abs (A_ij · y_i)` are the sizes of the terms that `d_j` is made of. A maximization is the minimization of `−Cost · x`, with the signs of the multipliers and of the bound changed back in the answer.

**What `Optimal_Verified` proves** (`Theorem_Optimal`). `X` satisfies the constraints within the primal tolerance, `Objective` and `Dual_Bound` are no further apart than the gap allows, and for every point `x` that satisfies all constraints,

```
Cost · x ≥ Dual_Bound − Rounding · Σ_j s_j · abs x_j
```

where the sum is over the variables that lack a bound.

- **If every variable has two bounds**, the sum is empty: no feasible point is better than the answer by more than the gap, without any condition.
- **If a variable lacks a bound**, the same is true of your problem, or of one that differs from it by at most one part in 10¹¹ (`Rounding`) in the coefficients of such variables: a change that small in `Cost_j` and `A_ij` is enough to make `d_j` zero. So the answer can only be wrong if the 11th digit of a coefficient decides it.

**Exact points and tolerances.** The statement is about points that satisfy the constraints exactly. `X` need not: it can violate a bound within the primal tolerance, and so be better than every exact point. Usually the difference is as small as the tolerance. Where rows nearly contradict each other, it can be large, or there is no exact point at all: `x + 2y = 3` and `x + 2y = 3.0000002` have no solution, but (3, 0) satisfies both within the tolerance.

**Bounds help, if they are real ones.** A bound of 1.0E9 that only means "no bound" can be worse than none: if the sign of a reduced cost selects it, the rounding error of this cost, multiplied by 1.0E9, becomes a part of the dual bound, and the gap becomes too large to verify. If the other bound of the variable is near, or if it has no other, the solvers avoid this: they give the variable a reduced cost just above its rounding error, with the sign for which the far bound does not count. That does not help if both bounds are far away (from about 1.0E6), if the solutions themselves reach that far, or if the variable could go all the way to the far bound without a change of the objective. So give the range that a variable can really have, or leave the bound out.

### An infeasible problem

`Farkas` has a multiplier for each row. Used as `y` with all costs zero, they prove a dual bound above zero for a problem whose objective is zero everywhere: a contradiction. The check asks for more: the contradiction has to remain if every bound `b` gives way by `Primal · max (1, abs b)`.

**What `Infeasible_Verified` proves** (`Theorem_Infeasible`). No point satisfies the constraints, not even within the primal tolerance. If a variable lacks a bound, this is true of your problem, or of one that differs from it by at most one part in 10¹¹, as above.

### An unbounded problem

`X` is a feasible point and `Ray` a direction.

**What `Unbounded_Verified` proves** (`Theorem_Unbounded`). For every step `t ≥ 0`, the point `X + t · Ray` keeps the bounds of the variables as well as `X` does, and its objective value is better by `t` times a positive rate. No row moves towards one of its bounds, but for rounding errors: for each unit of `t`, at most `Rounding` times the sizes of the terms `A_ij · Ray_j`, added up. As above, this is exact for a problem that differs from yours by at most one part in 10¹¹ in the coefficients: there, no row moves towards a bound at all.

### A call that ends early

If `Max_Iterations` ends a call before the method is done, the status is one of these two, and `Is_Stopped` is `True`:

- `Feasible_Suboptimal`: `X` satisfies the constraints within the primal tolerance, and `Objective` is its value within the gap. No bound is known for the points that the method has not seen: `Dual_Bound` is the worst value that there is, −1.0E150 for a minimization and 1.0E150 for a maximization.
- `Iteration_Limit`: there is no such point yet.

`Continue` goes on with the step that would have come next. However a solve is divided into calls, it takes the same steps and ends with the same answer. Each `Iterations` is the number of steps of that call alone. The problem and the tolerances must be those of the call before. If they are not, the answer is still checked against the problem as it is now, as after a [warm start](#warm-starts).

### Numerical difficulties

`Numerical_Difficulties` claims nothing. It means that the solver came to an end, but its answer did not pass the check; scaling the problem so that typical values are between 0.001 and 1000 usually helps.

## Convex quadratic programs (`Optimization.QP`)

Minimize `½ xᵀ Q x + Linear.Cost · x` subject to the constraints of `Linear`, whose `Sense` must be `Minimize`. `Q` must be symmetric (otherwise `Invalid_Model`) and positive semidefinite. `Q` holds the second derivatives: for `x₁²`, `Q (1, 1)` is 2.

The definitions are those of linear programs, with the gradient `g = Q x + Cost` at the answer in the place of `Cost`. The dual bound is that of the tangent at the answer:

```
Dual_Bound ≤ dual bound of g with Row_Dual − ½ Xᵀ Q X
```

An answer whose gap is closed satisfies the Karush-Kuhn-Tucker conditions within the tolerances.

**What `Optimal_Verified` proves** (`Theorem_QP_Optimal`). The statement of `Theorem_Optimal`, with the sizes of all terms of `g_j` in the place of `abs Cost_j`, for every feasible point `x` with `(x − X)ᵀ Q (x − X) ≥ 0`. For a positive semidefinite `Q` these are all feasible points.

**What `Nonconvex_Objective` proves.** `Ray` is a direction with `Rayᵀ Q Ray < 0`: `Q` is not positive semidefinite. The solver gives this status when it meets such a direction. It does not test every `Q` for it: a `Q` that is not positive semidefinite can also lead to `Optimal_Verified`, for a point that satisfies the KKT conditions but need not be the best one. That `Q` is positive semidefinite is for the caller to ensure; `Gᵀ G`, `diag (non-negative)` and sums of these are.

**What `Unbounded_Verified` proves** (`Theorem_QP_Unbounded`). As for linear programs. The objective has no curvature along `Ray`, or only as much as rounding errors leave: at most `Rounding` times the sizes of the terms of `Rayᵀ Q Ray`, added up.

### Warm starts

`Solve_Again` starts from the bounds that held at the last answer in the same workspace. The matrix `A` must be the same as in that call; `Q`, the costs and the bounds can be different. If `A` is not the same, the answer is still checked against the problem as it is now: the worst that can happen is `Numerical_Difficulties`.

## Mixed-integer linear programs (`Optimization.MIP`)

A linear program in which the variables that `Is_Integer` marks take whole numbers only. These variables need two bounds of at most 1.0E9 in size.

- In an answer, they *are* whole numbers, exactly, and within their bounds without any tolerance. The rows and the other variables satisfy their bounds within the primal tolerance.
- **A row in which all variables are whole numbers** holds more closely, because a tolerance that is small for a bound of 2.0E7 would still be two whole units. It may miss a bound `b` by at most `Primal + Rounding · (Σ_j abs (A_ij · X_j) + abs b)`. So it holds exactly if its coefficients and bounds are whole numbers, too, and these sizes add up to less than `0.9 / Rounding`, which is 9·10¹⁰ by default (`Theorem_Whole_Row`).
- `Dual_Bound` is the least of the bounds that certificates proved for the parts of the search tree.
- `Optimal_Verified`: the objective value is within the gap of `Dual_Bound`.
- `Feasible_Suboptimal`: the gap is larger, because a part of the tree was left undecided: one of the limits ended the call, the node pool was full, or rounding errors got in the way. The point is feasible and `Dual_Bound` still says how much better another one could be.
- `Infeasible_Verified`: every part of the search tree was proved to be empty, by a Farkas certificate or by a row that the bounds of its variables keep out of its own bounds.
- `Unbounded_Verified`: `X` is feasible, and `Ray` leaves the whole numbers as they are.
- `Iteration_Limit`: there is no feasible point yet, but a part of the tree was left undecided at one of the limits or because the pool was full. With a higher limit or a larger pool, there may be an answer.
- `Numerical_Difficulties`: there is no feasible point either, and rounding errors left a part of the tree undecided.

**What `Dual_Bound` and `Infeasible_Verified` prove** (`Holds_For_All`). Call a point a solution if it satisfies the constraints exactly and has whole numbers where it must.

- **If every variable has two bounds**, no solution is better than `Dual_Bound`, also when the search was cut short, and an `Infeasible_Verified` problem has no solution. Problems with integer variables only are always of this kind, and so are those of the builders below.
- **If a continuous variable lacks a bound**, the certificate of each node says what it says for a linear program, see [above](#an-optimal-answer). That the nodes together are the whole problem is then tested, not proved; see [assurance.md](assurance.md).

There are two limits for a call: `Max_Solves` nodes, and `Max_Iterations` pivots for all of them together. If one of them ends the call, `Is_Stopped` is `True`, and `Continue` goes on from there, even in the middle of a node. The workspace keeps the best point and the open nodes, so that `X`, `Dual_Bound` and the status are those of the whole search so far, and not of the last call alone. However the search is divided, it visits the same nodes and ends with the same answer. If the problem or the tolerances are not those of the call that stopped, `Continue` begins a new search.

The pool holds the *open* nodes. The search goes to the bottom first, so that for variables that are 0 or 1, one more than their number is enough. Variables with a larger range can need more: one more than the sum of `Upper − Lower` over them is always enough. If the pool is full, the search leaves the node undecided, and the status is that of a limit.

The model builders:

| Procedure | Problem |
|---|---|
| `Set_Knapsack` | Maximize `Value · x`, `Weight · x ≤ Capacity`, `0 ≤ x_j ≤ Copies_j` whole |
| `Set_Lot_Assignment` | Each lot goes to one line, `Σ Load ≤ Capacity` for each line, least total cost |
| `Make_Patterns`, `Set_Cutting_Stock` | One-dimensional cutting stock: all maximal cutting patterns with a saw kerf, and how often to use each of them |

## Assignments and network flows (`Optimization.Flow`)

Everything is in 64-bit integers: there are no tolerances. Costs, supplies and capacities are at most 10¹² in size.

### Assignments

`Solve_Assignment` gives each row of a cost matrix a column of its own, at the least total cost. There must be at least as many columns as rows. The answer has the prices that prove it:

```
Row_Price (i) + Col_Price (j) ≤ Cost (i, j)      for all pairs
Row_Price (i) + Col_Price (j) = Cost (i, j)      for the pairs of the answer
Col_Price (j) ≤ 0, and = 0 for a column that is not used
```

**What it proves** (`Theorem_Least_Assignment`). No other assignment costs less than `Total`. There is no status: the postcondition of the procedure says that every call ends with such an answer.

### Minimum-cost flows

Node `v` adds `Supply (v)` units to the flow, or takes out as many if that is negative; arc `a` carries up to `Capacity (a)` units from node `From (a)` to node `To (a)`, for `Cost (a)` each. The flow has to take every unit of supply to where it is needed. Costs may be negative, and several arcs may join the same nodes.

An optimal answer has a price (a dual potential) for each node. With the reduced cost `Cost (a) + Potential (From (a)) − Potential (To (a))`:

```
reduced cost ≥ 0    for an arc that is not full
reduced cost ≤ 0    for an arc that is not empty
```

**What `Optimal_Verified` proves** (`Theorem_Least_Flow`). `Flow` keeps all capacities and supplies, and no other flow costs less.

**What `Infeasible_Verified` proves** (`Theorem_No_Flow`). There is no flow: the nodes in `Cut` together supply more than the arcs out of them can carry, or need more than the arcs into them can.

`Iteration_Limit` says that `Max_Augmentations` paths were not enough, and `Continue` goes on from there, if the network is still the same. Until the end, the flow that the workspace keeps does not take every unit of supply to its place, so the answer has none.

If the cost of the flow gets beyond 4 · 10¹⁸ in size, while `Cost (a) · Flow (a)` is added up arc by arc in their order, the status is `Invalid_Model`. A larger unit for the costs helps then.

### Transportation

`Set_Transportation` makes a network for goods that go from sources with a supply to destinations with a demand: source `i` is node `i`, destination `j` is node `Num_Sources + j`, and the last node takes the supplies that nobody needs, for nothing. `Route` is the arc for a source and a destination.

## Matrices with few entries (`Optimization.Sparse`)

The solvers work on dense matrices. `Sparse_Matrix` holds compressed sparse columns, and `Unpack` turns them into the dense matrix of a problem. `Is_Well_Formed` says what the columns must be like: offsets that do not decrease, and rows that increase within a column.

## The C API

[ada_optimization.h](../src/c_api/ada_optimization.h) has the same problems, with these differences:

- Matrices are stored by rows, and indexes start at 0. A column that no row has gets the row −1.
- Infinities are allowed as bounds.
- The workspace is a block of bytes, whose size a function returns.
- Results of the calls (`adaopt_result`) are separate from what the solver found (`adaopt_status`).
- `can_continue` in a solution is what `Is_Stopped` says. If the workspace has changed since, `adaopt_..._continue` notices it and begins anew.
