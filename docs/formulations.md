# Problems, signs and certificates

This document defines what the solvers solve, what the numbers in an answer mean, and what each verified status proves. The same definitions, in exact arithmetic and readable by GNATprove, are in [optimization-spec.ads](../src/optimization-spec.ads) and [optimization-spec-flow.ads](../src/optimization-spec-flow.ads); the theorems at the end of each section are proved in [optimization-spec-lemmas.ads](../src/optimization-spec-lemmas.ads) and [optimization-spec-flow-lemmas.ads](../src/optimization-spec-flow-lemmas.ads). [assurance.md](assurance.md) says what the proofs cover.

## Linear programs (`Optimization.LP`)

Minimize or maximize `Cost · x` subject to

```
Row_Min ≤ A x ≤ Row_Max
Lower   ≤   x ≤ Upper
```

- A bound of `Infinity_Bound` (1.0E30) in size is absent. `Row_Min (I) = Row_Max (I)` makes an equation.
- A problem that is only declared has variables of zero or more, no costs, and rows without bounds.
- Coefficients are at most 1.0E15 in size. NaN and infinities are not values of the types.
- A lower bound above its upper bound makes the status `Invalid_Model`.

### Tolerances

| Component | Default | Meaning |
|---|---|---|
| `Primal` | 1.0E-7 | How far a point may violate a bound `b` of a variable or a row: `Primal · max (1, abs b)` |
| `Dual` | 1.0E-7 | How far the reduced cost of variable `j` may have the wrong sign where the bound that would justify it is absent: `Dual · max (1, abs Cost (j))`. Where the bound exists, no tolerance is needed: the reduced cost counts in the dual bound |
| `Gap` | 1.0E-7 | How far the objective value may be from its proved bound: `Gap · max (1, abs Objective)` |

Each can be from 1.0E-14 to 1.0E-2. A check compares with these limits after adding a bound on its own rounding errors, so an answer that a check accepts is within them exactly.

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

A term that needs an absent bound counts as zero. For a row, its multiplier must not have that sign at all; for a variable, `d_j` may have it within the dual tolerance. A maximization is the minimization of `−Cost · x`, with the signs of the multipliers and of the bound changed back in the answer.

**What `Optimal_Verified` proves** (`Theorem_Optimal`). For every point `x` that satisfies all constraints,

```
Cost · x ≥ Objective − Gap · max (1, abs Objective)
                     − Dual · Σ_j max (1, abs Cost_j) · abs x_j
```

where the last sum is over the variables that lack a bound. If every variable has two bounds, it is zero, and the answer is optimal within the gap without any condition.

**Bounds help, if they are real ones.** A bound of 1.0E6 that only means "no bound" is worse than none: the rounding error of a reduced cost, multiplied by 1.0E6, becomes a part of the dual bound, and the gap can become too large to verify. Give the range that a variable can really have, or leave the bound out.

### An infeasible problem

`Farkas` has a multiplier for each row. Used as `y` with all costs zero, they prove a dual bound above zero for a problem whose objective is zero everywhere: a contradiction.

**What `Infeasible_Verified` proves** (`Theorem_Infeasible`). No point satisfies the constraints, except perhaps one whose variables without a bound add up to `1 / Dual` (10 million by default) or more in size. If every variable has two bounds, there is none at all.

### An unbounded problem

`X` is a feasible point and `Ray` a direction.

**What `Unbounded_Verified` proves** (`Theorem_Unbounded`). For every step `t ≥ 0`, the point `X + t · Ray` keeps every bound of a variable, its objective value is better by `t` times a positive rate, and each row moves towards a bound by at most `Dual` per unit of improvement.

### The other statuses

`Iteration_Limit` and `Numerical_Difficulties` claim nothing. The second one means that the solver came to an end, but its answer did not pass the check; scaling the problem so that typical values are between 0.001 and 1000 usually helps.

## Convex quadratic programs (`Optimization.QP`)

Minimize `½ xᵀ Q x + Linear.Cost · x` subject to the constraints of `Linear`, whose `Sense` must be `Minimize`. `Q` must be symmetric (otherwise `Invalid_Model`) and positive semidefinite. `Q` holds the second derivatives: for `x₁²`, `Q (1, 1)` is 2.

The definitions are those of linear programs, with the gradient `g = Q x + Cost` at the answer in the place of `Cost`. The dual bound is that of the tangent at the answer:

```
Dual_Bound ≤ dual bound of g with Row_Dual − ½ Xᵀ Q X
```

An answer whose gap is closed satisfies the Karush-Kuhn-Tucker conditions within the tolerances.

**What `Optimal_Verified` proves** (`Theorem_QP_Optimal`). The statement of `Theorem_Optimal`, with `abs g_j` in the place of `abs Cost_j`, for every feasible point `x` with `(x − X)ᵀ Q (x − X) ≥ 0`. For a positive semidefinite `Q` these are all feasible points.

**What `Nonconvex_Objective` proves.** `Ray` is a direction with `Rayᵀ Q Ray < 0`: `Q` is not positive semidefinite. The solver gives this status when it meets such a direction. It does not test every `Q` for it: a `Q` that is not positive semidefinite can also lead to `Optimal_Verified`, for a point that satisfies the KKT conditions but need not be the best one. That `Q` is positive semidefinite is for the caller to ensure; `Gᵀ G`, `diag (non-negative)` and sums of these are.

**What `Unbounded_Verified` proves** (`Theorem_QP_Unbounded`). As for linear programs, except that rounding may leave some curvature along `Ray`: the objective falls by at least `1 / (2 · Dual)` (5 million by default).

### Warm starts

`Solve_Again` starts from the bounds that held at the last answer in the same workspace. The matrix `A` must be the same as in that call; `Q`, the costs and the bounds can be different. If `A` is not the same, the answer is still checked against the problem as it is now: the worst that can happen is `Numerical_Difficulties`.

## Mixed-integer linear programs (`Optimization.MIP`)

A linear program in which the variables that `Is_Integer` marks take whole numbers only. These variables need two bounds of at most 1.0E9 in size.

- In an answer, they *are* whole numbers, exactly. The rows and the other variables satisfy their bounds within the primal tolerance.
- `Dual_Bound` is the least of the bounds that certificates proved for the parts of the search tree.
- `Optimal_Verified`: the objective value is within the gap of `Dual_Bound`.
- `Feasible_Suboptimal`: the search ended early, since `Max_Solves` nodes were used up or the node pool was full, and the gap is larger. The point is feasible and `Dual_Bound` still says how much better another one could be.
- `Infeasible_Verified`: a Farkas certificate was accepted for every part of the search tree.

The pool holds the *open* nodes. The search goes to the bottom first, so that for variables that are 0 or 1, one more than their number is enough. Variables with a larger range can need more; if the pool is full, the search leaves the node aside and says so in the status.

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

A total cost beyond 4 · 10¹⁸ gives `Invalid_Model`.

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
