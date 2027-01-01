/* What the C API answers to wrong arguments: every function gets every
 * argument that it checks wrong once, and nothing else. The answer has to be
 * the result code that the header promises, and the solution has to stay as it
 * was. */

#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "ada_optimization.h"
#include "checks.h"
#include "test_c_api.h"

typedef const void *constant;
typedef void *pointer;

/* What the calls may write to, and how it was before a call */
typedef struct {
    double x[2], row_dual[1], farkas[1], ray[2];
    adaopt_solution solution;
    adaopt_mip_solution mip;
    adaopt_assignment assignment;
    int32_t col_of[1], row_of[2];
    int64_t flow[1], potential[1];
    int32_t cut[1];
    adaopt_flow_solution flow_solution;
    adaopt_transportation goods;
    int64_t shipped[2];
} results;

static results out, kept;

static void keep(void)
{
    memcpy(&kept, &out, sizeof out);
}

static int is_kept(void)
{
    return memcmp(&kept, &out, sizeof out) == 0;
}

/* CALL has to return CODE while VARIABLE has this VALUE. */
#define REFUSE(code, call, type, variable, value)                           \
    do {                                                                    \
        type const right = (variable);                                      \
        keep();                                                             \
        (variable) = (value);                                               \
        CHECK((call) == (code));                                            \
        (variable) = right;                                                 \
        CHECK(is_kept());                                                   \
    } while (0)

/* ---- Linear, quadratic and mixed-integer programs ----------------------- */

/* Minimize x1 + 2 x2 with 1 <= x1 + x2 <= 5: the best point is (1, 0). */
static double cost[2] = {1.0, 2.0}, a[2] = {1.0, 1.0};
static double lower[2] = {0.0, 0.0}, upper[2] = {9.0, 9.0};
static double row_min[1] = {1.0}, row_max[1] = {5.0};
static double q[4] = {0.0, 0.0, 0.0, 0.0};
static int32_t is_integer[2] = {1, 1};
static adaopt_tolerances tolerances = {1e-7, 1e-9, 1e-7};
static adaopt_problem problem;
static int32_t verified;

/* The arguments of a call */
static struct {
    constant problem, q, is_integer;
    int32_t warm_start, max_nodes, max_solves, max_iterations;
    pointer workspace;
    size_t size;
    pointer solution, mip, verified;
} with;

static int32_t lp_solve(void)
{
    return adaopt_lp_solve(with.problem, with.max_iterations, &tolerances,
                           with.workspace, with.size, with.solution);
}

static int32_t lp_continue(void)
{
    return adaopt_lp_continue(with.problem, with.max_iterations, &tolerances,
                              with.workspace, with.size, with.solution);
}

static int32_t lp_certify(void)
{
    return adaopt_lp_certify(with.problem, &tolerances, with.workspace,
                             with.size, with.solution);
}

/* A call that is refused verifies nothing. */
static int32_t lp_verify(void)
{
    int32_t code;
    verified = 7;
    code = adaopt_lp_verify(with.problem, &tolerances, with.workspace,
                            with.size, with.solution, with.verified);
    CHECK(verified == (with.verified == NULL ? 7 : code == ADAOPT_OK));
    return code;
}

static int32_t qp_solve(void)
{
    return adaopt_qp_solve(with.problem, with.q, with.warm_start,
                           with.max_iterations, &tolerances, with.workspace,
                           with.size, with.solution);
}

static int32_t qp_continue(void)
{
    return adaopt_qp_continue(with.problem, with.q, with.max_iterations,
                              &tolerances, with.workspace, with.size,
                              with.solution);
}

static int32_t qp_certify(void)
{
    return adaopt_qp_certify(with.problem, with.q, &tolerances,
                             with.workspace, with.size, with.solution);
}

static int32_t qp_verify(void)
{
    int32_t code;
    verified = 7;
    code = adaopt_qp_verify(with.problem, with.q, &tolerances, with.workspace,
                            with.size, with.solution, with.verified);
    CHECK(verified == (with.verified == NULL ? 7 : code == ADAOPT_OK));
    return code;
}

static int32_t mip_solve(void)
{
    return adaopt_mip_solve(with.problem, with.is_integer, with.max_nodes,
                            with.max_solves, with.max_iterations, &tolerances,
                            with.workspace, with.size, with.mip);
}

static int32_t mip_continue(void)
{
    return adaopt_mip_continue(with.problem, with.is_integer, with.max_nodes,
                               with.max_solves, with.max_iterations,
                               &tolerances, with.workspace, with.size,
                               with.mip);
}

/* None of these is a coefficient, or a number of a solution. */
static void refuse_numbers(int32_t (*call)(void), double *numbers, int count)
{
    const double wrong[5] = {NAN, INFINITY, -INFINITY, 1e200, -1e200};
    int j, k;
    for (j = 0; j < count; ++j)
        for (k = 0; k < 5; ++k)
            REFUSE(ADAOPT_INVALID_VALUE, call(), double, numbers[j],
                   wrong[k]);
}

static void refuse_tolerance(int32_t (*call)(void), double *tolerance)
{
    const double wrong[5] = {NAN, 0.0, 0.9e-14, 1.1e-2, -1e-7};
    int k;
    for (k = 0; k < 5; ++k)
        REFUSE(ADAOPT_INVALID_VALUE, call(), double, *tolerance, wrong[k]);
}

/* The part that the programs of all kinds have in common. The workspace has
 * room for a few bytes more than a call needs. */
static void test_problem(int32_t (*call)(void), size_t size)
{
    memset(&problem, 0, sizeof problem);
    problem.num_vars = 2;
    problem.num_rows = 1;
    problem.cost = cost;
    problem.lower = lower;
    problem.upper = upper;
    problem.a = a;
    problem.row_min = row_min;
    problem.row_max = row_max;
    memset(&out, 0, sizeof out);
    out.x[0] = 1.0;
    out.row_dual[0] = 1.0;
    out.solution.objective = 1.0;
    out.solution.dual_bound = 1.0 - 1e-9;
    out.solution.x = out.x;
    out.solution.row_dual = out.row_dual;
    out.solution.farkas = out.farkas;
    out.solution.ray = out.ray;
    out.mip.x = out.x;
    out.mip.ray = out.ray;
    with.problem = &problem;
    with.q = q;
    with.is_integer = is_integer;
    with.warm_start = 0;
    with.max_nodes = 3;
    with.max_solves = 100;
    with.max_iterations = 100;
    with.workspace = allocate(size + 8);
    with.size = size + 8;
    with.solution = &out.solution;
    with.mip = &out.mip;
    with.verified = &verified;
    CHECK(call() == ADAOPT_OK);
    with.size = size;
    CHECK(call() == ADAOPT_OK);

    REFUSE(ADAOPT_NULL_POINTER, call(), constant, with.problem, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, problem.cost, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, problem.a, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.workspace, NULL);
    REFUSE(ADAOPT_WORKSPACE_TOO_SMALL, call(), size_t, with.size, size - 1);
    REFUSE(ADAOPT_WORKSPACE_TOO_SMALL, call(), size_t, with.size, 0);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, problem.num_vars, 0);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, problem.num_vars, -1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, problem.num_vars,
           ADAOPT_MAX_DIMENSION + 1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, problem.num_rows, -1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, problem.num_rows,
           ADAOPT_MAX_DIMENSION + 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, problem.sense, -1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, problem.sense, 2);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, problem.reserved, 1);
    refuse_numbers(call, cost, 2);
    refuse_numbers(call, a, 2);
    REFUSE(ADAOPT_INVALID_VALUE, call(), double, cost[0],
           1.001 * ADAOPT_MAX_COEFFICIENT);
    REFUSE(ADAOPT_INVALID_VALUE, call(), double, a[1],
           -1.001 * ADAOPT_MAX_COEFFICIENT);
    REFUSE(ADAOPT_INVALID_VALUE, call(), double, lower[0], NAN);
    REFUSE(ADAOPT_INVALID_VALUE, call(), double, upper[1], NAN);
    REFUSE(ADAOPT_INVALID_VALUE, call(), double, row_min[0], NAN);
    REFUSE(ADAOPT_INVALID_VALUE, call(), double, row_max[0], NAN);
    refuse_tolerance(call, &tolerances.primal);
    refuse_tolerance(call, &tolerances.rounding);
    refuse_tolerance(call, &tolerances.gap);

    /* Two mistakes do not make it right. */
    problem.cost = NULL;
    problem.a = NULL;
    CHECK(call() == ADAOPT_NULL_POINTER);
    problem.cost = cost;
    problem.a = a;
    problem.sense = 2;
    problem.reserved = 1;
    CHECK(call() == ADAOPT_INVALID_VALUE);
    problem.sense = 0;
    problem.reserved = 0;
    with.solution = NULL;
    with.mip = NULL;
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.workspace, NULL);
    with.solution = &out.solution;
    with.mip = &out.mip;
}

/* The numbers that the check of a solution reads, for each status */
static void test_numbers_read(int32_t (*call)(void), int is_quadratic)
{
    out.solution.status = ADAOPT_OPTIMAL_VERIFIED;
    refuse_numbers(call, out.x, 2);
    refuse_numbers(call, out.row_dual, 1);
    refuse_numbers(call, &out.solution.objective, 1);
    refuse_numbers(call, &out.solution.dual_bound, 1);
    out.solution.status = ADAOPT_INFEASIBLE_VERIFIED;
    refuse_numbers(call, out.farkas, 1);
    out.solution.status = ADAOPT_UNBOUNDED_VERIFIED;
    refuse_numbers(call, out.x, 2);
    refuse_numbers(call, out.ray, 2);
    if (is_quadratic) {
        out.solution.status = ADAOPT_NONCONVEX_OBJECTIVE;
        refuse_numbers(call, out.ray, 2);
    }
}

static void test_linear_solver(int32_t (*call)(void), size_t size)
{
    test_problem(call, size);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.solution, NULL);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, with.max_iterations, -1);
    free(with.workspace);
}

static void test_linear(void)
{
    const size_t size = adaopt_lp_workspace_size(2, 1);

    test_linear_solver(lp_solve, size);
    test_linear_solver(lp_continue, size);

    test_problem(lp_certify, size);
    REFUSE(ADAOPT_NULL_POINTER, lp_certify(), pointer, with.solution, NULL);
    refuse_numbers(lp_certify, out.x, 2);
    refuse_numbers(lp_certify, out.row_dual, 1);
    free(with.workspace);

    test_problem(lp_verify, size);
    REFUSE(ADAOPT_NULL_POINTER, lp_verify(), pointer, with.solution, NULL);
    REFUSE(ADAOPT_NULL_POINTER, lp_verify(), pointer, with.verified, NULL);
    test_numbers_read(lp_verify, 0);
    free(with.workspace);
}

/* This leaves the workspace to its caller. */
static void test_quadratic_solver(int32_t (*call)(void), size_t size)
{
    test_problem(call, size);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, with.q, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.solution, NULL);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, with.max_iterations, -1);
    refuse_numbers(call, q, 4);
}

static void test_quadratic(void)
{
    const size_t size = adaopt_qp_workspace_size(2, 1);

    test_quadratic_solver(qp_continue, size);
    free(with.workspace);

    test_quadratic_solver(qp_solve, size);
    REFUSE(ADAOPT_INVALID_VALUE, qp_solve(), int32_t, with.warm_start, -1);
    REFUSE(ADAOPT_INVALID_VALUE, qp_solve(), int32_t, with.warm_start, 2);
    with.warm_start = 1;
    with.max_iterations = -1;
    CHECK(qp_solve() == ADAOPT_INVALID_VALUE);
    with.warm_start = 2;
    CHECK(qp_solve() == ADAOPT_INVALID_VALUE);
    free(with.workspace);

    test_problem(qp_certify, size);
    REFUSE(ADAOPT_NULL_POINTER, qp_certify(), constant, with.q, NULL);
    REFUSE(ADAOPT_NULL_POINTER, qp_certify(), pointer, with.solution, NULL);
    refuse_numbers(qp_certify, q, 4);
    refuse_numbers(qp_certify, out.x, 2);
    refuse_numbers(qp_certify, out.row_dual, 1);
    free(with.workspace);

    test_problem(qp_verify, size);
    REFUSE(ADAOPT_NULL_POINTER, qp_verify(), constant, with.q, NULL);
    REFUSE(ADAOPT_NULL_POINTER, qp_verify(), pointer, with.solution, NULL);
    REFUSE(ADAOPT_NULL_POINTER, qp_verify(), pointer, with.verified, NULL);
    refuse_numbers(qp_verify, q, 4);
    test_numbers_read(qp_verify, 1);
    free(with.workspace);
}

static void test_mixed_solver(int32_t (*call)(void))
{
    const size_t size = adaopt_mip_workspace_size(2, 1, 3);

    test_problem(call, size);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, with.is_integer, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.mip, NULL);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, with.max_nodes, 0);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, with.max_nodes,
           ADAOPT_MAX_DIMENSION + 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, with.max_solves, -1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, with.max_iterations, -1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, is_integer[0], 2);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, is_integer[1], -1);
    with.max_solves = -1;
    with.max_iterations = -1;
    CHECK(call() == ADAOPT_INVALID_VALUE);
    with.max_solves = 0;
    with.max_iterations = 0;
    CHECK(call() == ADAOPT_OK);
    is_integer[0] = 2;
    is_integer[1] = 2;
    CHECK(call() == ADAOPT_INVALID_VALUE);
    is_integer[0] = 1;
    is_integer[1] = 1;
    free(with.workspace);
}

static void test_mixed(void)
{
    test_mixed_solver(mip_solve);
    test_mixed_solver(mip_continue);
}

/* ---- Whole numbers ------------------------------------------------------ */

static void refuse_longs(int32_t (*call)(void), int64_t *number, int64_t least,
                         int64_t largest)
{
    REFUSE(ADAOPT_INVALID_VALUE, call(), int64_t, *number, least - 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int64_t, *number, largest + 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int64_t, *number, INT64_MIN);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int64_t, *number, INT64_MAX);
}

static int64_t costs[2] = {3, 4};

static int32_t assignment_solve(void)
{
    return adaopt_assignment_solve(with.solution, with.workspace, with.size);
}

static void test_assignment(void)
{
    const size_t size = adaopt_assignment_workspace_size(1, 2);
    adaopt_assignment *const it = &out.assignment;

    memset(&out, 0, sizeof out);
    it->num_rows = 1;
    it->num_cols = 2;
    it->cost = costs;
    it->col_of = out.col_of;
    it->row_of = out.row_of;
    with.workspace = allocate(size + 8);
    with.size = size + 8;
    with.solution = it;
    CHECK(assignment_solve() == ADAOPT_OK);
    with.size = size;
    CHECK(assignment_solve() == ADAOPT_OK);

    REFUSE(ADAOPT_NULL_POINTER, assignment_solve(), pointer, with.solution,
           NULL);
    REFUSE(ADAOPT_NULL_POINTER, assignment_solve(), pointer, with.workspace,
           NULL);
    REFUSE(ADAOPT_NULL_POINTER, assignment_solve(), constant, it->cost, NULL);
    REFUSE(ADAOPT_WORKSPACE_TOO_SMALL, assignment_solve(), size_t, with.size,
           size - 1);
    REFUSE(ADAOPT_INVALID_SIZE, assignment_solve(), int32_t, it->num_rows,
           -1);
    REFUSE(ADAOPT_INVALID_SIZE, assignment_solve(), int32_t, it->num_rows, 3);
    REFUSE(ADAOPT_INVALID_SIZE, assignment_solve(), int32_t, it->num_cols,
           ADAOPT_MAX_DIMENSION + 1);
    REFUSE(ADAOPT_INVALID_SIZE, assignment_solve(), int32_t, it->num_cols, 0);
    refuse_longs(assignment_solve, &costs[0], -ADAOPT_MAX_COST,
                 ADAOPT_MAX_COST);
    refuse_longs(assignment_solve, &costs[1], -ADAOPT_MAX_COST,
                 ADAOPT_MAX_COST);
    it->num_rows = ADAOPT_MAX_DIMENSION + 1;
    it->num_cols = ADAOPT_MAX_DIMENSION + 1;
    CHECK(assignment_solve() == ADAOPT_INVALID_SIZE);
    it->num_rows = -1;
    it->num_cols = -1;
    CHECK(assignment_solve() == ADAOPT_INVALID_SIZE);
    CHECK(adaopt_assignment_solve(NULL, NULL, size) == ADAOPT_NULL_POINTER);
    free(with.workspace);
}

/* One node and one arc from it to itself. The arc costs less than nothing and
 * is full. */
static int64_t supply[1] = {0}, capacity[1] = {2}, arc_cost[1] = {-1};
static int32_t from[1] = {0}, to[1] = {0};
static adaopt_network network = {1, 1, supply, from, to, capacity, arc_cost};

static int32_t flow_solve(void)
{
    return adaopt_flow_solve(with.problem, with.max_iterations,
                             with.workspace, with.size, with.solution);
}

static int32_t flow_continue(void)
{
    return adaopt_flow_continue(with.problem, with.max_iterations,
                                with.workspace, with.size, with.solution);
}

static int32_t flow_verify(void)
{
    int32_t code;
    verified = 7;
    code = adaopt_flow_verify(with.problem, with.workspace, with.size,
                              with.solution, with.verified);
    CHECK(with.verified == NULL ? verified == 7
          : verified == 0 || (code == ADAOPT_OK && verified == 1));
    return code;
}

/* What the functions for networks have in common */
static void test_network(int32_t (*call)(void))
{
    const size_t size = adaopt_flow_workspace_size(1, 1);

    memset(&out, 0, sizeof out);
    out.flow[0] = 2;
    out.flow_solution.total = -2;
    out.flow_solution.flow = out.flow;
    out.flow_solution.potential = out.potential;
    out.flow_solution.cut = out.cut;
    with.problem = &network;
    with.max_iterations = 9;
    with.workspace = allocate(size + 8);
    with.size = size + 8;
    with.solution = &out.flow_solution;
    with.verified = &verified;
    CHECK(call() == ADAOPT_OK);
    with.size = size;
    CHECK(call() == ADAOPT_OK);

    REFUSE(ADAOPT_NULL_POINTER, call(), constant, with.problem, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, network.supply, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, network.from, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, network.to, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, network.capacity, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, network.cost, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.workspace, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.solution, NULL);
    REFUSE(ADAOPT_WORKSPACE_TOO_SMALL, call(), size_t, with.size, size - 1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, network.num_nodes, -1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, network.num_nodes,
           ADAOPT_MAX_DIMENSION + 1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, network.num_arcs, -1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, network.num_arcs,
           ADAOPT_MAX_DIMENSION + 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, from[0], -1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, from[0], 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, from[0],
           ADAOPT_MAX_DIMENSION);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, to[0], -1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, to[0], 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, to[0], INT32_MAX);
    refuse_longs(call, supply, -ADAOPT_MAX_FLOW, ADAOPT_MAX_FLOW);
    refuse_longs(call, capacity, 0, ADAOPT_MAX_FLOW);
    refuse_longs(call, arc_cost, -ADAOPT_MAX_COST, ADAOPT_MAX_COST);

    /* Two mistakes do not make it right. */
    supply[0] = ADAOPT_MAX_FLOW + 1;
    to[0] = 1;
    CHECK(call() == ADAOPT_INVALID_VALUE);
    supply[0] = 0;
    to[0] = 0;
    with.solution = NULL;
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.workspace, NULL);
    with.solution = &out.flow_solution;
}

static void test_flow_solver(int32_t (*call)(void))
{
    test_network(call);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, with.max_iterations, -1);
    with.max_iterations = 0;
    CHECK(call() == ADAOPT_OK);
    free(with.workspace);
}

static void test_flow(void)
{
    const int64_t largest = INT64_C(4000000000000000000);

    test_flow_solver(flow_solve);
    test_flow_solver(flow_continue);

    test_network(flow_verify);
    REFUSE(ADAOPT_NULL_POINTER, flow_verify(), pointer, with.verified, NULL);
    CHECK(flow_verify() == ADAOPT_OK && verified == 1);
    REFUSE(ADAOPT_NULL_POINTER, flow_verify(), pointer,
           out.flow_solution.flow, NULL);
    REFUSE(ADAOPT_NULL_POINTER, flow_verify(), pointer,
           out.flow_solution.potential, NULL);
    refuse_longs(flow_verify, out.flow, 0, ADAOPT_MAX_FLOW);
    refuse_longs(flow_verify, out.potential, -largest, largest);
    out.flow_solution.cut = NULL;
    CHECK(flow_verify() == ADAOPT_OK && verified == 1);

    /* More supply than the arc takes away from its node */
    supply[0] = 1;
    out.cut[0] = 1;
    out.flow_solution.status = ADAOPT_INFEASIBLE_VERIFIED;
    CHECK(flow_verify() == ADAOPT_NULL_POINTER);
    out.flow_solution.cut = out.cut;
    out.flow_solution.flow = NULL;
    out.flow_solution.potential = NULL;
    CHECK(flow_verify() == ADAOPT_OK && verified == 1);
    REFUSE(ADAOPT_INVALID_VALUE, flow_verify(), int32_t, out.cut[0], 2);
    REFUSE(ADAOPT_INVALID_VALUE, flow_verify(), int32_t, out.cut[0], -1);
    out.cut[0] = 0;
    CHECK(flow_verify() == ADAOPT_OK && verified == 0);

    /* No other status proves anything. */
    out.cut[0] = 1;
    out.flow_solution.status = ADAOPT_ITERATION_LIMIT;
    CHECK(flow_verify() == ADAOPT_OK && verified == 0);
    REFUSE(ADAOPT_INVALID_VALUE, flow_verify(), int32_t, to[0], 1);
    supply[0] = 0;
    free(with.workspace);
}

/* ---- Transportation ----------------------------------------------------- */

static int64_t goods[2] = {5, 6}, wanted[1] = {7};

static int32_t transportation_solve(void)
{
    return adaopt_transportation_solve(with.solution, with.max_iterations,
                                       with.workspace, with.size);
}

static int32_t transportation_continue(void)
{
    return adaopt_transportation_continue(with.solution, with.max_iterations,
                                          with.workspace, with.size);
}

static void test_transportation_solver(int32_t (*call)(void))
{
    const size_t size = adaopt_transportation_workspace_size(2, 1);
    adaopt_transportation *const it = &out.goods;

    memset(&out, 0, sizeof out);
    it->num_sources = 2;
    it->num_destinations = 1;
    it->cost = costs;
    it->supply = goods;
    it->demand = wanted;
    it->shipped = out.shipped;
    with.max_iterations = 9;
    with.workspace = allocate(size + 8);
    with.size = size + 8;
    with.solution = it;
    CHECK(call() == ADAOPT_OK);
    with.size = size;
    CHECK(call() == ADAOPT_OK);

    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.solution, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, it->cost, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, it->supply, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), constant, it->demand, NULL);
    REFUSE(ADAOPT_NULL_POINTER, call(), pointer, with.workspace, NULL);
    REFUSE(ADAOPT_WORKSPACE_TOO_SMALL, call(), size_t, with.size, size - 1);
    REFUSE(ADAOPT_INVALID_VALUE, call(), int32_t, with.max_iterations, -1);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, it->num_sources, 0);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, it->num_sources,
           ADAOPT_MAX_DIMENSION);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, it->num_destinations, 0);
    REFUSE(ADAOPT_INVALID_SIZE, call(), int32_t, it->num_destinations,
           ADAOPT_MAX_DIMENSION + 1);
    refuse_longs(call, &costs[1], -ADAOPT_MAX_COST, ADAOPT_MAX_COST);
    refuse_longs(call, &goods[0], 0, ADAOPT_MAX_FLOW);
    refuse_longs(call, &wanted[0], 0, ADAOPT_MAX_FLOW);
    /* Each supply is possible, but not their sum. */
    REFUSE(ADAOPT_INVALID_VALUE, call(), int64_t, goods[0], ADAOPT_MAX_FLOW);
    with.max_iterations = 0;
    CHECK(call() == ADAOPT_OK);
    free(with.workspace);
}

static void test_transportation(void)
{
    test_transportation_solver(transportation_solve);
    test_transportation_solver(transportation_continue);
}

/* ---- Sizes of workspaces ------------------------------------------------ */

static void test_sizes(void)
{
    const int32_t wrong[4] =
        {-1, ADAOPT_MAX_DIMENSION + 1, INT32_MIN, INT32_MAX};
    int k;

    for (k = 0; k < 4; ++k) {
        const int32_t n = wrong[k];
        CHECK(adaopt_lp_workspace_size(n, 1) == 0);
        CHECK(adaopt_lp_workspace_size(1, n) == 0);
        CHECK(adaopt_qp_workspace_size(n, 1) == 0);
        CHECK(adaopt_qp_workspace_size(1, n) == 0);
        CHECK(adaopt_mip_workspace_size(n, 1, 1) == 0);
        CHECK(adaopt_mip_workspace_size(1, n, 1) == 0);
        CHECK(adaopt_mip_workspace_size(1, 1, n) == 0);
        CHECK(adaopt_assignment_workspace_size(n, n) == 0);
        CHECK(adaopt_assignment_workspace_size(0, n) == 0);
        CHECK(adaopt_flow_workspace_size(n, 1) == 0);
        CHECK(adaopt_flow_workspace_size(1, n) == 0);
        CHECK(adaopt_transportation_workspace_size(n, 1) == 0);
        CHECK(adaopt_transportation_workspace_size(1, n) == 0);
    }
    CHECK(adaopt_lp_workspace_size(0, 1) == 0);
    CHECK(adaopt_qp_workspace_size(0, 1) == 0);
    CHECK(adaopt_mip_workspace_size(0, 1, 1) == 0);
    CHECK(adaopt_mip_workspace_size(1, 1, 0) == 0);
    CHECK(adaopt_assignment_workspace_size(3, 2) == 0);
    CHECK(adaopt_transportation_workspace_size(0, 1) == 0);
    CHECK(adaopt_transportation_workspace_size(1, 0) == 0);
    CHECK(adaopt_transportation_workspace_size(1, 524288) == 0);
    CHECK(adaopt_transportation_workspace_size(1048576, 1) == 0);
    CHECK(adaopt_transportation_workspace_size(1048576, 1048576) == 0);

    CHECK(adaopt_lp_workspace_size(1, 0) > 0);
    CHECK(adaopt_qp_workspace_size(1, 0) > 0);
    CHECK(adaopt_mip_workspace_size(1, 0, 1) > 0);
    CHECK(adaopt_assignment_workspace_size(0, 0) > 0);
    CHECK(adaopt_assignment_workspace_size(2, 2) > 0);
    CHECK(adaopt_flow_workspace_size(0, 0) > 0);
    CHECK(adaopt_transportation_workspace_size(1, 524287) > 0);
    CHECK(adaopt_transportation_workspace_size(524288, 1) > 0);

    /* The largest problems of all do not fit into a computer, but their sizes
     * fit into a number. */
    CHECK(adaopt_lp_workspace_size(ADAOPT_MAX_DIMENSION,
                                   ADAOPT_MAX_DIMENSION)
          > ((size_t)ADAOPT_MAX_DIMENSION * ADAOPT_MAX_DIMENSION) * 8);
}

void test_wrong_arguments(void)
{
    test_linear();
    test_quadratic();
    test_mixed();
    test_assignment();
    test_flow();
    test_transportation();
    test_sizes();
}
