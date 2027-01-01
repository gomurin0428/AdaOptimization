/* AdaOptimization: optimization solvers with machine-checked answers.
 *
 * The C API of the shared library "adaoptimization", for 64-bit systems. The
 * solvers are written in Ada/SPARK and proved free of run-time errors; this
 * layer checks and copies what comes from C, and is not proved itself.
 *
 * Every function that solves something
 *   - takes its memory from the caller. adaopt_..._workspace_size says how
 *     many bytes are needed for a size (0: not a possible size). There is no
 *     allocation, no global state and no input or output, so that calls with
 *     different workspaces can run at the same time;
 *   - returns an adaopt_result, which says whether the call made sense. What
 *     the solver found is in the status of the solution.
 *
 * Time limits, and stopping a solver: each call ends after as many steps as it
 * is given, and adaopt_..._continue goes on from there. So the caller can look
 * at a clock between two parts of the work, or at a flag that says to stop:
 *
 *   result = adaopt_lp_solve(&problem, 1000, NULL, space, size, &solution);
 *   while (result == ADAOPT_OK && solution.can_continue && !is_late())
 *       result = adaopt_lp_continue(&problem, 1000, NULL, space, size,
 *                                   &solution);
 *
 * However the work is divided, the solver takes the same steps and finds the
 * same answer. Each solution counts the steps of its own call alone. The
 * problem, the tolerances and the workspace must be those of the call before.
 * If the workspace has changed since, or the call before was not ended by its
 * limit, adaopt_..._continue does the same as adaopt_..._solve.
 *
 * What the library cannot check: that each pointer other than NULL leads to an
 * array of the length given here, which is aligned for its type, does not
 * overlap the workspace, and is not changed by anyone else during a call.
 *
 * Loading the library starts no thread and changes nothing about signals. On
 * Windows, it makes a copy of the command line, which unloading does not free.
 *
 * Matrices are dense and stored by rows. Indexes start at 0.
 *
 * SPDX-License-Identifier: MIT OR Apache-2.0
 */
#ifndef ADA_OPTIMIZATION_H
#define ADA_OPTIMIZATION_H

#include <stddef.h>
#include <stdint.h>

/* ADAOPT_STATIC is for the tests of the library, which are linked with its
 * object files. */
#if defined(_WIN32) && !defined(ADAOPT_STATIC)
#  define ADAOPT_API __declspec(dllimport)
#else
#  define ADAOPT_API
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* The version of this API. It changes whenever a program that was compiled
 * with an older header would not work with the library any more, for example
 * because a struct has a new member. adaopt_version returns that of the
 * library: a program that may meet another library than the one it was
 * compiled for should compare the two before any other call. */
#define ADAOPT_API_VERSION 2

/* What a function returns. The solution is only written for ADAOPT_OK. */
typedef enum adaopt_result {
    ADAOPT_OK                  = 0,
    ADAOPT_NULL_POINTER        = 1,
    ADAOPT_INVALID_SIZE        = 2,
    /* A NaN, a number out of its range (below), or an impossible option */
    ADAOPT_INVALID_VALUE       = 3,
    ADAOPT_WORKSPACE_TOO_SMALL = 4,
    /* On Windows, a pointer that leads nowhere; on other systems, that ends
     * the program. Nothing else is expected to lead to this: please report
     * it. */
    ADAOPT_INTERNAL_ERROR      = 5
} adaopt_result;

/* What a solver found. "Verified" means that the answer has passed a check
 * that does not depend on how it was found. */
typedef enum adaopt_status {
    /* The best objective value, within the tolerances */
    ADAOPT_OPTIMAL_VERIFIED       = 0,
    /* A feasible point, but a limit ended the search for a better one */
    ADAOPT_FEASIBLE_SUBOPTIMAL    = 1,
    ADAOPT_INFEASIBLE_VERIFIED    = 2,
    ADAOPT_UNBOUNDED_VERIFIED     = 3,
    /* A limit that the caller has set ended the search, and there is no
     * feasible point to show */
    ADAOPT_ITERATION_LIMIT        = 4,
    /* Rounding errors kept the solver from an answer it could verify */
    ADAOPT_NUMERICAL_DIFFICULTIES = 5,
    /* The quadratic term is not positive semidefinite */
    ADAOPT_NONCONVEX_OBJECTIVE    = 6,
    /* The problem contradicts the rules for it, such as a lower bound above
     * its upper bound */
    ADAOPT_INVALID_MODEL          = 7
} adaopt_status;

/* A bound of this size or more, such as an infinity, is no bound. */
#define ADAOPT_INFINITY 1.0e20

/* Coefficients (cost, a, q) must not be larger than this in size. */
#define ADAOPT_MAX_COEFFICIENT 1.0e15

/* The most variables, rows, nodes or arcs */
#define ADAOPT_MAX_DIMENSION 1048576

/* Each from 1e-14 to 1e-2; a null pointer in their place means the values
 * given here. docs/formulations.md says what they mean exactly. */
typedef struct adaopt_tolerances {
    double primal;          /* 1e-7: how far a point may violate a constraint,
                             * relative to the size of its bound */
    double rounding;        /* 1e-11: how much of a sum may be a rounding
                             * error, relative to the sizes of its terms. An
                             * answer of another solver may need as much as
                             * that solver was allowed, such as 1e-7. */
    double gap;             /* 1e-7: how far the objective value may be from
                             * its bound, relative to its size */
} adaopt_tolerances;

/* Minimize (sense 0) or maximize (sense 1) cost * x subject to
 *   row_min <= a * x <= row_max  and  lower <= x <= upper. */
typedef struct adaopt_problem {
    int32_t num_vars;       /* 1 or more */
    int32_t num_rows;       /* 0 or more */
    int32_t sense;
    int32_t reserved;       /* 0 */
    const double *cost;     /* num_vars */
    const double *lower;    /* num_vars, or NULL: all 0 */
    const double *upper;    /* num_vars, or NULL: no upper bounds */
    const double *a;        /* num_rows * num_vars, by rows */
    const double *row_min;  /* num_rows, or NULL: no lower bounds */
    const double *row_max;  /* num_rows, or NULL: no upper bounds */
} adaopt_problem;

/* The caller supplies the arrays; NULL for those that are not wanted. Those
 * that the status does not mention are set to zeros. */
typedef struct adaopt_solution {
    int32_t status;         /* adaopt_status */
    int32_t iterations;
    int32_t can_continue;   /* 1: the limit has ended the call, and
                             * adaopt_..._continue goes on from there */
    int32_t reserved;       /* 0 */
    double objective;       /* optimal, suboptimal: the value of x */
    double dual_bound;      /* optimal: no feasible point is better than this,
                             * which is within the gap of the objective;
                             * suboptimal: +-1e150, for no bound is known */
    double *x;              /* num_vars: optimal, the best point; suboptimal
                             * and unbounded, a feasible one */
    double *row_dual;       /* num_rows: optimal, how the best objective value
                             * changes with the bound that a row is held at */
    double *farkas;         /* num_rows: infeasible, multipliers of the rows
                             * that prove it */
    double *ray;            /* num_vars: unbounded, the direction in which the
                             * objective improves without end; nonconvex, one
                             * along which it curves down */
} adaopt_solution;

ADAOPT_API int32_t adaopt_version(void);

/* ---- Linear programs --------------------------------------------------- */

ADAOPT_API size_t adaopt_lp_workspace_size(int32_t num_vars,
                                           int32_t num_rows);

ADAOPT_API int32_t adaopt_lp_solve(const adaopt_problem *problem,
                                   int32_t max_iterations,
                                   const adaopt_tolerances *tolerances,
                                   void *workspace, size_t workspace_size,
                                   adaopt_solution *solution);

ADAOPT_API int32_t adaopt_lp_continue(const adaopt_problem *problem,
                                      int32_t max_iterations,
                                      const adaopt_tolerances *tolerances,
                                      void *workspace, size_t workspace_size,
                                      adaopt_solution *solution);

/* Checks x and row_dual, from any solver, and writes the rest: the status
 * (ADAOPT_OPTIMAL_VERIFIED, ADAOPT_NUMERICAL_DIFFICULTIES if they do not prove
 * that, or ADAOPT_INVALID_MODEL), the objective, the bound, and zeros for what
 * is left. Nothing but x and row_dual is read. The elements of row_dual that
 * have a sign which their row does not allow come back as zeros: solvers leave
 * some of the size of rounding errors. */
ADAOPT_API int32_t adaopt_lp_certify(const adaopt_problem *problem,
                                     const adaopt_tolerances *tolerances,
                                     void *workspace, size_t workspace_size,
                                     adaopt_solution *solution);

/* Sets *verified to 1 if the solution proves what its status says, and to 0
 * otherwise: optimal with x, row_dual, objective and dual_bound, suboptimal
 * with x and objective, infeasible with farkas, unbounded with x and ray.
 * Nothing else is read, and NULL arrays count as zeros. Every number is held
 * to its word: a dual_bound that is just the objective is a little too good in
 * most cases, so an optimal solution of another solver should go through
 * adaopt_lp_certify instead. */
ADAOPT_API int32_t adaopt_lp_verify(const adaopt_problem *problem,
                                    const adaopt_tolerances *tolerances,
                                    void *workspace, size_t workspace_size,
                                    adaopt_solution *solution,
                                    int32_t *verified);

/* ---- Convex quadratic programs ----------------------------------------- */

/* Minimize x * q * x / 2 + cost * x subject to the same constraints. The
 * sense must be 0, and q (num_vars * num_vars) symmetric and positive
 * semidefinite. */

ADAOPT_API size_t adaopt_qp_workspace_size(int32_t num_vars,
                                           int32_t num_rows);

/* warm_start 1: go on from the answer that the last call with this workspace
 * found for a problem of the same size with the same a, but perhaps another
 * q, other costs and bounds. If there was no such call, or the workspace has
 * changed since, it is an ordinary start, as with 0. With another a, an answer
 * is verified like any other, but the status can be numerical difficulties
 * where an ordinary start would find the best point. */
ADAOPT_API int32_t adaopt_qp_solve(const adaopt_problem *problem,
                                   const double *q,
                                   int32_t warm_start,
                                   int32_t max_iterations,
                                   const adaopt_tolerances *tolerances,
                                   void *workspace, size_t workspace_size,
                                   adaopt_solution *solution);

ADAOPT_API int32_t adaopt_qp_continue(const adaopt_problem *problem,
                                      const double *q,
                                      int32_t max_iterations,
                                      const adaopt_tolerances *tolerances,
                                      void *workspace, size_t workspace_size,
                                      adaopt_solution *solution);

/* The same as for linear programs. A problem with a sense of 1 or a q that is
 * not symmetric is an invalid model, and no solution of it is verified. That q
 * is positive semidefinite, they take for granted. The status nonconvex is
 * verified with ray. */
ADAOPT_API int32_t adaopt_qp_certify(const adaopt_problem *problem,
                                     const double *q,
                                     const adaopt_tolerances *tolerances,
                                     void *workspace, size_t workspace_size,
                                     adaopt_solution *solution);

ADAOPT_API int32_t adaopt_qp_verify(const adaopt_problem *problem,
                                    const double *q,
                                    const adaopt_tolerances *tolerances,
                                    void *workspace, size_t workspace_size,
                                    adaopt_solution *solution,
                                    int32_t *verified);

/* ---- Mixed-integer linear programs ------------------------------------- */

typedef struct adaopt_mip_solution {
    int32_t status;         /* adaopt_status */
    int32_t nodes;          /* linear programs solved */
    int32_t iterations;     /* and the steps that they took */
    int32_t can_continue;   /* 1: one of the limits has ended the call, and
                             * adaopt_mip_continue goes on from there */
    double objective;       /* optimal, suboptimal: the value of x */
    double dual_bound;      /* the same: no feasible point is better than this
                             * (+-1e150 if the search ended without a bound) */
    double *x;              /* num_vars, or NULL: the best point found, or a
                             * feasible one if the problem is unbounded */
    double *ray;            /* num_vars, or NULL: unbounded, the direction in
                             * which the objective improves without end */
} adaopt_mip_solution;

/* max_nodes: how many nodes can be open at the same time. One more than the
 * number of integer variables is enough if those are 0 or 1. Where there is no
 * room for two more, a part of the search is left out: the status can be that
 * of a limit then, while can_continue is 0. */
ADAOPT_API size_t adaopt_mip_workspace_size(int32_t num_vars,
                                            int32_t num_rows,
                                            int32_t max_nodes);

/* is_integer (num_vars): 1 for the variables that take whole numbers only,
 * else 0. Those need a lower and an upper bound of at most 1e9 in size.
 * max_solves limits the nodes, and max_iterations the steps for all of them
 * together. */
ADAOPT_API int32_t adaopt_mip_solve(const adaopt_problem *problem,
                                    const int32_t *is_integer,
                                    int32_t max_nodes,
                                    int32_t max_solves,
                                    int32_t max_iterations,
                                    const adaopt_tolerances *tolerances,
                                    void *workspace, size_t workspace_size,
                                    adaopt_mip_solution *solution);

ADAOPT_API int32_t adaopt_mip_continue(const adaopt_problem *problem,
                                       const int32_t *is_integer,
                                       int32_t max_nodes,
                                       int32_t max_solves,
                                       int32_t max_iterations,
                                       const adaopt_tolerances *tolerances,
                                       void *workspace, size_t workspace_size,
                                       adaopt_mip_solution *solution);

/* ---- Assignments, exact ------------------------------------------------ */

/* No cost must be larger than this in size, and no supply, demand or capacity
 * than ADAOPT_MAX_FLOW. What a flow costs in all has a limit of its own, see
 * the status in adaopt_flow_solution. */
#define ADAOPT_MAX_COST INT64_C(1000000000000)
#define ADAOPT_MAX_FLOW INT64_C(1000000000000)

/* Gives each row a column of its own at the least total cost. The prices prove
 * that it is the least: row_price[i] + col_price[j] is not more than the cost
 * of any pair, and equal to that of each pair in the answer. This solver has
 * no limit: it goes to the end, in the order of num_rows * num_rows * num_cols
 * operations at most. */
typedef struct adaopt_assignment {
    int32_t num_rows;       /* not more than num_cols */
    int32_t num_cols;
    const int64_t *cost;    /* num_rows * num_cols, by rows */
    int64_t total;          /* out */
    int32_t *col_of;        /* out, num_rows, or NULL */
    int32_t *row_of;        /* out, num_cols, or NULL; -1: none */
    int64_t *row_price;     /* out, num_rows, or NULL */
    int64_t *col_price;     /* out, num_cols, or NULL: 0 or less, and 0 if no
                             * row has the column */
} adaopt_assignment;

ADAOPT_API size_t adaopt_assignment_workspace_size(int32_t num_rows,
                                                   int32_t num_cols);

ADAOPT_API int32_t adaopt_assignment_solve(adaopt_assignment *problem,
                                           void *workspace,
                                           size_t workspace_size);

/* ---- Network flows and transportation, exact --------------------------- */

/* Arc k carries up to capacity[k] units from node from[k] to node to[k] for
 * cost[k] each. A node adds supply units to the flow, or takes out as many if
 * that is negative. */
typedef struct adaopt_network {
    int32_t num_nodes;
    int32_t num_arcs;
    const int64_t *supply;    /* num_nodes */
    const int32_t *from;      /* num_arcs */
    const int32_t *to;        /* num_arcs */
    const int64_t *capacity;  /* num_arcs */
    const int64_t *cost;      /* num_arcs */
} adaopt_network;

typedef struct adaopt_flow_solution {
    int32_t status;         /* adaopt_status: optimal, infeasible, iteration
                             * limit, or invalid model: the cost of the flow,
                             * added up arc by arc, gets beyond 4e18 in size.
                             * Costs in a larger unit help then. */
    int32_t iterations;
    int32_t can_continue;   /* 1: the status is that of the limit, and
                             * adaopt_flow_continue goes on from there */
    int32_t reserved;       /* 0 */
    int64_t total;
    int64_t *flow;          /* num_arcs, or NULL */
    int64_t *potential;     /* num_nodes, or NULL: the prices that prove the
                             * flow to be the cheapest. cost[k] +
                             * potential[from[k]] - potential[to[k]] is 0 or
                             * more for each arc that is not full, and 0 or
                             * less for each that carries something. */
    int32_t *cut;           /* num_nodes, or NULL: infeasible, 1 for the nodes
                             * whose supply cannot leave them, or whose demand
                             * cannot reach them */
} adaopt_flow_solution;

ADAOPT_API size_t adaopt_flow_workspace_size(int32_t num_nodes,
                                             int32_t num_arcs);

ADAOPT_API int32_t adaopt_flow_solve(const adaopt_network *network,
                                     int32_t max_augmentations,
                                     void *workspace, size_t workspace_size,
                                     adaopt_flow_solution *solution);

ADAOPT_API int32_t adaopt_flow_continue(const adaopt_network *network,
                                        int32_t max_augmentations,
                                        void *workspace, size_t workspace_size,
                                        adaopt_flow_solution *solution);

/* Like adaopt_lp_verify, in exact arithmetic: flow and potential (optimal)
 * or cut (infeasible) must be there. */
ADAOPT_API int32_t adaopt_flow_verify(const adaopt_network *network,
                                      void *workspace, size_t workspace_size,
                                      adaopt_flow_solution *solution,
                                      int32_t *verified);

/* Goods from sources, which have up to supply of them, to destinations, which
 * need demand of them. num_sources * (num_destinations + 1) must not be more
 * than ADAOPT_MAX_DIMENSION, nor num_destinations than 524287. The supplies
 * must not add up to more than ADAOPT_MAX_FLOW, and neither must the
 * demands. The prices are the potentials of a flow from the sources to the
 * destinations: cost + source_price - destination_price is 0 or more where
 * more could be shipped, and 0 or less where something is. */
typedef struct adaopt_transportation {
    int32_t num_sources;
    int32_t num_destinations;
    const int64_t *cost;      /* num_sources * num_destinations, by sources */
    const int64_t *supply;    /* num_sources, 0 or more */
    const int64_t *demand;    /* num_destinations, 0 or more */
    int32_t status;           /* out, as for flows */
    int32_t iterations;       /* out */
    int32_t can_continue;     /* out, as for flows */
    int32_t reserved;         /* out, 0 */
    int64_t total;            /* out */
    int64_t *shipped;         /* out, like cost, or NULL */
    int64_t *source_price;    /* out, num_sources, or NULL */
    int64_t *destination_price; /* out, num_destinations, or NULL */
} adaopt_transportation;

ADAOPT_API size_t adaopt_transportation_workspace_size(
    int32_t num_sources, int32_t num_destinations);

ADAOPT_API int32_t adaopt_transportation_solve(
    adaopt_transportation *problem, int32_t max_augmentations,
    void *workspace, size_t workspace_size);

ADAOPT_API int32_t adaopt_transportation_continue(
    adaopt_transportation *problem, int32_t max_augmentations,
    void *workspace, size_t workspace_size);

#ifdef __cplusplus
}
#endif

#endif /* ADA_OPTIMIZATION_H */
