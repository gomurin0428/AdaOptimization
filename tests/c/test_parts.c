/* Solving in parts: whatever the limit of each call is, the answer is that of
 * a single call, to the last bit. Where the workspace is not as the last call
 * left it, the solver starts again. */

#include <math.h>
#include <stdlib.h>
#include <string.h>

#include "ada_optimization.h"
#include "checks.h"
#include "test_c_api.h"

/* ---- One problem of each kind ------------------------------------------- */

/* No x below the last row_min is feasible, so that it takes a few steps to get
 * to a point that is, and a few more to the best one. */
static const double cost[5] = {-3.0, -2.0, -4.0, -1.0, -5.0};
static const double upper[5] = {6.0, 6.0, 6.0, 6.0, 6.0};
static const double a[20] = {1.0, 1.0, 2.0, 1.0, 3.0,
                             2.0, 0.0, 3.0, 1.0, 1.0,
                             1.0, 4.0, 0.0, 2.0, 1.0,
                             1.0, 1.0, 1.0, 1.0, 1.0};
static const double row_min[4] = {-INFINITY, -INFINITY, -INFINITY, 7.5};
static const double row_max[4] = {20.0, 17.0, 23.0, 11.5};
static const double q[25] = {4.0, 0.5, 0.5, 0.5, 0.5,
                             0.5, 4.0, 0.5, 0.5, 0.5,
                             0.5, 0.5, 4.0, 0.5, 0.5,
                             0.5, 0.5, 0.5, 4.0, 0.5,
                             0.5, 0.5, 0.5, 0.5, 4.0};
static const int32_t is_integer[5] = {1, 1, 1, 1, 1};
static adaopt_problem problem = {
    5, 4, 0, 0, cost, NULL, upper, a, row_min, row_max};

/* From node 0 to node 3, by way of 1 and 2 */
static const int64_t node_supply[4] = {5, 0, 0, -5};
static const int32_t from[5] = {0, 0, 1, 1, 2};
static const int32_t to[5] = {1, 2, 2, 3, 3};
static const int64_t capacity[5] = {4, 2, 2, 3, 5};
static const int64_t arc_cost[5] = {2, 2, 1, 3, 1};
static const adaopt_network network = {
    4, 5, node_supply, from, to, capacity, arc_cost};

static const int64_t prices[6] = {8, 6, 10, 9, 12, 13};
static const int64_t supply[2] = {35, 50};
static const int64_t demand[3] = {45, 20, 15};

/* ---- What the calls write ----------------------------------------------- */

typedef struct {
    adaopt_solution solution;
    adaopt_mip_solution mip;
    adaopt_flow_solution flow;
    adaopt_transportation goods;
    double x[5], row_dual[4], farkas[4], ray[5];
    int64_t arc_flow[5], potential[4], shipped[6], source_price[2];
    int64_t destination_price[3];
    int32_t cut[4];
} results;

static results out, whole;
static char *workspace;
static size_t size;
static int32_t max_nodes = 31;

static void forget_results(void)
{
    memset(&out, 0xA5, sizeof out);
    out.solution.x = out.x;
    out.solution.row_dual = out.row_dual;
    out.solution.farkas = out.farkas;
    out.solution.ray = out.ray;
    out.mip.x = out.x;
    out.mip.ray = out.ray;
    out.flow.flow = out.arc_flow;
    out.flow.potential = out.potential;
    out.flow.cut = out.cut;
    out.goods.num_sources = 2;
    out.goods.num_destinations = 3;
    out.goods.cost = prices;
    out.goods.supply = supply;
    out.goods.demand = demand;
    out.goods.shipped = out.shipped;
    out.goods.source_price = out.source_price;
    out.goods.destination_price = out.destination_price;
}

/* ---- The calls with a limit --------------------------------------------- */

static int32_t lp_solve(int32_t limit)
{
    return adaopt_lp_solve(&problem, limit, NULL, workspace, size,
                           &out.solution);
}

static int32_t lp_continue(int32_t limit)
{
    return adaopt_lp_continue(&problem, limit, NULL, workspace, size,
                              &out.solution);
}

static int32_t qp_solve(int32_t limit)
{
    return adaopt_qp_solve(&problem, q, 0, limit, NULL, workspace, size,
                           &out.solution);
}

static int32_t qp_continue(int32_t limit)
{
    return adaopt_qp_continue(&problem, q, limit, NULL, workspace, size,
                              &out.solution);
}

static int32_t mip_solve(int32_t limit)
{
    return adaopt_mip_solve(&problem, is_integer, max_nodes, 1000, limit,
                            NULL, workspace, size, &out.mip);
}

static int32_t mip_continue(int32_t limit)
{
    return adaopt_mip_continue(&problem, is_integer, max_nodes, 1000, limit,
                               NULL, workspace, size, &out.mip);
}

static int32_t flow_solve(int32_t limit)
{
    return adaopt_flow_solve(&network, limit, workspace, size, &out.flow);
}

static int32_t flow_continue(int32_t limit)
{
    return adaopt_flow_continue(&network, limit, workspace, size, &out.flow);
}

static int32_t goods_solve(int32_t limit)
{
    return adaopt_transportation_solve(&out.goods, limit, workspace, size);
}

static int32_t goods_continue(int32_t limit)
{
    return adaopt_transportation_continue(&out.goods, limit, workspace, size);
}

typedef struct {
    int32_t (*solve)(int32_t limit);
    int32_t (*go_on)(int32_t limit);
    const int32_t *status, *can_continue;
    int32_t *steps;
} solver;

static const solver lp = {
    lp_solve, lp_continue, &out.solution.status, &out.solution.can_continue,
    &out.solution.iterations};
static const solver qp = {
    qp_solve, qp_continue, &out.solution.status, &out.solution.can_continue,
    &out.solution.iterations};
static const solver mip = {
    mip_solve, mip_continue, &out.mip.status, &out.mip.can_continue,
    &out.mip.iterations};
static const solver flow = {
    flow_solve, flow_continue, &out.flow.status, &out.flow.can_continue,
    &out.flow.iterations};
static const solver goods = {
    goods_solve, goods_continue, &out.goods.status, &out.goods.can_continue,
    &out.goods.iterations};

/* ---- The tests ---------------------------------------------------------- */

/* Only the numbers of steps and of nodes may differ from those of a single
 * call: then, the first call left something to do. */
static int is_same(const solver *it, int32_t steps)
{
    const int is_right = *it->steps == steps;
    *it->steps = it == &mip ? whole.mip.iterations
        : it == &flow ? whole.flow.iterations
        : it == &goods ? whole.goods.iterations : whole.solution.iterations;
    out.mip.nodes = whole.mip.nodes;
    return is_right && memcmp(&out, &whole, sizeof out) == 0;
}

/* A slow library gets fewer of the calls. */
static void test_solver(const solver *it, size_t needed, int is_slow)
{
    const size_t step = is_slow ? needed / 9 : 1;
    int32_t steps, limit, sum;
    size_t place;
    int unnoticed = 0, wrong = 0;

    size = needed;
    workspace = allocate(size);
    forget_results();
    CHECK(it->solve(1000) == ADAOPT_OK);
    CHECK(*it->status == ADAOPT_OPTIMAL_VERIFIED && *it->can_continue == 0);
    whole = out;
    steps = *it->steps;
    CHECK(steps >= 3);

    /* One stop after any number of steps */
    for (limit = 0; limit < steps; limit += is_slow ? steps / 4 + 1 : 1) {
        forget_results();
        CHECK(it->solve(limit) == ADAOPT_OK);
        CHECK(*it->status == ADAOPT_ITERATION_LIMIT
              || *it->status == ADAOPT_FEASIBLE_SUBOPTIMAL);
        CHECK(*it->can_continue == 1 && *it->steps == limit);
        forget_results();
        CHECK(it->go_on(1000) == ADAOPT_OK);
        CHECK(is_same(it, steps - limit));
    }

    /* A stop after each step */
    forget_results();
    CHECK(it->solve(1) == ADAOPT_OK);
    for (sum = 1; *it->can_continue == 1 && sum < 1000; sum += *it->steps) {
        CHECK(*it->steps == 1);
        forget_results();
        CHECK(it->go_on(1) == ADAOPT_OK);
    }
    CHECK(sum == steps);
    CHECK(is_same(it, *it->steps));

    /* A call that is refused changes nothing, */
    forget_results();
    CHECK(it->solve(2) == ADAOPT_OK);
    CHECK(it->go_on(-1) == ADAOPT_INVALID_VALUE);
    --size;
    CHECK(it->go_on(1000) == ADAOPT_WORKSPACE_TOO_SMALL);
    ++size;
    CHECK(it->go_on(1000) == ADAOPT_OK);
    CHECK(is_same(it, steps - 2));

    /* but a byte that has changed does: the solver starts again. Those in
     * front of an aligned address do not count. */
    for (place = 0; place < size; place += step) {
        forget_results();
        if (it->solve(2) != ADAOPT_OK)
            ++wrong;
        workspace[place] ^= 0x55;
        if (it->go_on(1000) != ADAOPT_OK)
            ++wrong;
        if (*it->steps != steps) {
            ++unnoticed;
            *it->steps = steps;
        }
        if (!is_same(it, steps))
            ++wrong;
    }
    CHECK(wrong == 0);
    CHECK(unnoticed <= 15);

    /* So it does where no call has been before. */
    free(workspace);
    workspace = allocate(size);
    forget_results();
    CHECK(it->go_on(1000) == ADAOPT_OK);
    CHECK(is_same(it, steps));
    free(workspace);
}

/* A workspace that was left by another solver, or for another size */
static void test_other_workspaces(int is_slow)
{
    int32_t verified = -1;
    size_t k;
    const solver *const all[5] = {&lp, &qp, &mip, &flow, &goods};
    int32_t steps;

    size = adaopt_mip_workspace_size(5, 4, 31)
        + adaopt_qp_workspace_size(5, 4)
        + adaopt_transportation_workspace_size(2, 3);
    workspace = allocate(size);
    for (k = 0; k < 25; k += is_slow ? 7 : 1) {
        const solver *const first = all[k / 5], *const second = all[k % 5];
        forget_results();
        CHECK(second->solve(1000) == ADAOPT_OK);
        whole = out;
        steps = *second->steps;
        CHECK(first->solve(2) == ADAOPT_OK && *first->can_continue == 1);
        forget_results();
        CHECK(second->go_on(1000) == ADAOPT_OK);
        CHECK(is_same(second, first == second ? steps - 2 : steps));
    }

    /* A search with room for more nodes, or for fewer */
    for (k = 30; k <= 32; ++k) {
        max_nodes = (int32_t)k;
        forget_results();
        CHECK(mip_solve(1000) == ADAOPT_OK);
        whole = out;
        steps = out.mip.iterations;
        max_nodes = 31;
        CHECK(mip_solve(2) == ADAOPT_OK && out.mip.can_continue == 1);
        max_nodes = (int32_t)k;
        forget_results();
        CHECK(mip_continue(1000) == ADAOPT_OK);
        CHECK(is_same(&mip, k == 31 ? steps - 2 : steps));
    }
    max_nodes = 31;

    /* The check of a solution needs the workspace, too. */
    forget_results();
    CHECK(lp_solve(1000) == ADAOPT_OK);
    whole = out;
    steps = out.solution.iterations;
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &out.solution,
                           &verified) == ADAOPT_OK && verified == 1);
    CHECK(lp_solve(2) == ADAOPT_OK && out.solution.can_continue == 1);
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &out.solution,
                           &verified) == ADAOPT_OK);
    forget_results();
    CHECK(lp_continue(1000) == ADAOPT_OK);
    CHECK(is_same(&lp, steps));

    forget_results();
    CHECK(flow_solve(1000) == ADAOPT_OK);
    whole = out;
    steps = out.flow.iterations;
    CHECK(flow_solve(2) == ADAOPT_OK && out.flow.can_continue == 1);
    CHECK(adaopt_flow_verify(&network, workspace, size, &out.flow, &verified)
          == ADAOPT_OK && verified == 0);
    forget_results();
    CHECK(flow_continue(1000) == ADAOPT_OK);
    CHECK(is_same(&flow, steps));
    free(workspace);
}

/* If zeros are feasible and a variable has no bound that is good for its cost,
 * the method goes from one feasible point to the next. The last one but one is
 * no better than the best. */
static void test_suboptimal(const solver *it, size_t needed, int is_quadratic)
{
    const double *const matrix = is_quadratic ? q : NULL;
    int32_t verified = -1, steps;
    double best;
    int j;

    size = needed;
    workspace = allocate(size);
    problem.upper = NULL;
    problem.row_min = NULL;
    forget_results();
    CHECK(it->solve(1000) == ADAOPT_OK);
    steps = *it->steps;
    best = out.solution.objective;
    forget_results();
    CHECK(it->solve(steps - 1) == ADAOPT_OK);
    CHECK(*it->status == ADAOPT_FEASIBLE_SUBOPTIMAL);
    CHECK(out.solution.objective >= best - 1e-6);
    CHECK(out.solution.dual_bound == -1e150);
    for (j = 0; j < 5; ++j)
        CHECK(out.x[j] >= -1e-6 && out.ray[j] == 0.0);
    for (j = 0; j < 4; ++j)
        CHECK(out.row_dual[j] == 0.0 && out.farkas[j] == 0.0);

    /* The bound and all other arrays are not read. */
    out.solution.dual_bound = NAN;
    fill(out.row_dual, 4, NAN);
    for (j = 0; j < 3; ++j) {
        if (j == 1)
            out.solution.objective -= 0.01;
        if (j == 2) {
            out.solution.objective += 0.01;
            out.x[0] += 20.0;
        }
        CHECK((is_quadratic
               ? adaopt_qp_verify(&problem, matrix, NULL, workspace, size,
                                  &out.solution, &verified)
               : adaopt_lp_verify(&problem, NULL, workspace, size,
                                  &out.solution, &verified)) == ADAOPT_OK);
        CHECK(verified == (j == 0));
    }
    problem.upper = upper;
    problem.row_min = row_min;
    free(workspace);
}

void test_parts(int is_slow)
{
    test_solver(&lp, adaopt_lp_workspace_size(5, 4), is_slow);
    test_solver(&qp, adaopt_qp_workspace_size(5, 4), is_slow);
    test_solver(&mip, adaopt_mip_workspace_size(5, 4, 31), is_slow);
    test_solver(&flow, adaopt_flow_workspace_size(4, 5), is_slow);
    test_solver(&goods, adaopt_transportation_workspace_size(2, 3), is_slow);
    test_other_workspaces(is_slow);
    test_suboptimal(&lp, adaopt_lp_workspace_size(5, 4), 0);
    test_suboptimal(&qp, adaopt_qp_workspace_size(5, 4), 1);
}
