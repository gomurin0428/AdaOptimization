/* The C API from C: every function once, and what each of them answers to
 * wrong arguments. tests/differential does the same functions with thousands
 * of problems; these tests show that the header and the library agree. They
 * run with the shared library (main.c), and as a part of test_suite.adb, with
 * every contract checked. */

#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "ada_optimization.h"
#include "test_c_api.h"

static int checks = 0;
static int failures = 0;
static int stops = 0;
static int is_slow = 0;

#define CHECK(condition)                                                    \
    do {                                                                    \
        ++checks;                                                           \
        if (!(condition)) {                                                 \
            ++failures;                                                     \
            printf("FAILED: line %d: %s\n", __LINE__, #condition);          \
            if (stops)                                                      \
                exit(EXIT_FAILURE);                                         \
        }                                                                   \
    } while (0)

static int is_near(double a, double b)
{
    return fabs(a - b) <= 1e-6;
}

static void fill(double *values, int count, double value)
{
    int i;
    for (i = 0; i < count; ++i)
        values[i] = value;
}

static void *allocate(size_t size)
{
    void *memory = malloc(size);
    if (size == 0 || memory == NULL) {
        printf("no workspace\n");
        exit(EXIT_FAILURE);
    }
    /* Whatever is in the workspace must not matter. */
    memset(memory, 0xA5, size);
    return memory;
}

/* minimize -3 x1 - 2 x2 - 4 x3
 *   x1 + x2 + 2 x3 <= 8,  2 x1 + 3 x3 <= 12,  x >= 0 */
static const double lp_cost[3] = {-3.0, -2.0, -4.0};
static const double lp_a[6] = {1.0, 1.0, 2.0,
                               2.0, 0.0, 3.0};
static const double lp_row_max[2] = {8.0, 12.0};

static adaopt_problem lp_problem(void)
{
    adaopt_problem problem;
    memset(&problem, 0, sizeof problem);
    problem.num_vars = 3;
    problem.num_rows = 2;
    problem.cost = lp_cost;
    problem.a = lp_a;
    problem.row_max = lp_row_max;
    return problem;
}

static void test_lp(void)
{
    adaopt_problem problem = lp_problem();
    const size_t size = adaopt_lp_workspace_size(3, 2);
    void *workspace = allocate(size);
    double x[3], row_dual[2], farkas[2], ray[3];
    adaopt_solution solution;
    int32_t verified = -1;

    memset(&solution, 0, sizeof solution);
    solution.x = x;
    solution.row_dual = row_dual;
    solution.farkas = farkas;
    solution.ray = ray;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(is_near(solution.objective, -22.0));
    CHECK(is_near(solution.dual_bound, -22.0));
    CHECK(is_near(x[0], 6.0) && is_near(x[1], 2.0) && is_near(x[2], 0.0));
    CHECK(is_near(row_dual[0], -2.0) && is_near(row_dual[1], -0.5));

    /* The check of the certificate, for the right answer and wrong ones */
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK);
    CHECK(verified == 1);
    x[1] += 0.001;
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK);
    CHECK(verified == 0);
    x[1] -= 0.001;
    row_dual[0] = 2.0;
    CHECK(adaopt_lp_certify(&problem, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_NUMERICAL_DIFFICULTIES);
    row_dual[0] = -2.0;
    solution.objective = 0.0;
    CHECK(adaopt_lp_certify(&problem, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(is_near(solution.objective, -22.0));

    /* A row of zeros that has to be 1 or more */
    {
        const double a[6] = {1.0, 1.0, 2.0, 0.0, 0.0, 0.0};
        const double row_min[2] = {-INFINITY, 1.0};
        problem.a = a;
        problem.row_min = row_min;
        CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size,
                              &solution) == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_INFEASIBLE_VERIFIED);
        CHECK(farkas[1] > 0.0);
        CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                               &verified) == ADAOPT_OK && verified == 1);
    }

    /* No rows at all, and nothing that ends the way of x1 */
    problem = lp_problem();
    problem.num_rows = 0;
    CHECK(adaopt_lp_workspace_size(3, 0) <= size);
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_UNBOUNDED_VERIFIED);
    CHECK(-3.0 * ray[0] - 2.0 * ray[1] - 4.0 * ray[2] < 0.0);
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 1);

    /* A limit of the steps */
    problem = lp_problem();
    CHECK(adaopt_lp_solve(&problem, 0, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_ITERATION_LIMIT);

    /* The arrays of the solution can be left out. */
    solution.x = NULL;
    solution.row_dual = NULL;
    solution.farkas = NULL;
    solution.ray = NULL;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(is_near(solution.objective, -22.0));
    free(workspace);
}

/* Certify and verify read what they need, and nothing else: that may be
 * memory which nobody has written yet. */
static void test_certificates(void)
{
    adaopt_problem problem = lp_problem();
    const size_t size = adaopt_lp_workspace_size(3, 2);
    void *workspace = allocate(size);
    double x[3] = {6.0, 2.0, 0.0}, row_dual[2] = {-2.0, -0.5};
    double farkas[2], ray[3];
    adaopt_solution solution;
    int32_t verified = -1;

    memset(&solution, 0xA5, sizeof solution);
    solution.objective = NAN;
    solution.dual_bound = NAN;
    solution.x = x;
    solution.row_dual = row_dual;
    solution.farkas = farkas;
    solution.ray = ray;
    fill(farkas, 2, NAN);
    fill(ray, 3, INFINITY);
    CHECK(adaopt_lp_certify(&problem, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(solution.iterations == 0);
    CHECK(is_near(solution.objective, -22.0));
    CHECK(is_near(solution.dual_bound, -22.0));
    CHECK(x[0] == 6.0 && x[1] == 2.0 && x[2] == 0.0);
    CHECK(row_dual[0] == -2.0 && row_dual[1] == -0.5);
    CHECK(farkas[0] == 0.0 && farkas[1] == 0.0);
    CHECK(ray[0] == 0.0 && ray[1] == 0.0 && ray[2] == 0.0);

    fill(farkas, 2, NAN);
    fill(ray, 3, NAN);
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 1);
    x[2] = NAN;
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_INVALID_VALUE
          && verified == 0);
    CHECK(adaopt_lp_certify(&problem, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);
    x[2] = 0.0;
    solution.status = 77;
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 0);

    /* The sign of a multiplier that its row does not allow is noise: it is
     * gone afterwards, so that the solution can be verified. */
    {
        const double a[9] = {1.0, 1.0, 2.0, 2.0, 0.0, 3.0, 1.0, 0.0, 0.0};
        const double row_max[3] = {8.0, 12.0, 100.0};
        double prices[3] = {-2.0, -0.5, 1e-9};
        const size_t larger = adaopt_lp_workspace_size(3, 3);
        void *memory = allocate(larger);
        problem.num_rows = 3;
        problem.a = a;
        problem.row_max = row_max;
        solution.row_dual = prices;
        solution.farkas = NULL;
        CHECK(adaopt_lp_certify(&problem, NULL, memory, larger, &solution)
              == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
        CHECK(prices[2] == 0.0);
        CHECK(adaopt_lp_verify(&problem, NULL, memory, larger, &solution,
                               &verified) == ADAOPT_OK && verified == 1);
        free(memory);
        solution.row_dual = row_dual;
        solution.farkas = farkas;
    }

    /* Infeasible: only farkas counts. */
    {
        const double a[6] = {1.0, 1.0, 2.0, 0.0, 0.0, 0.0};
        const double row_min[2] = {-INFINITY, 1.0};
        problem = lp_problem();
        problem.a = a;
        problem.row_min = row_min;
        solution.status = ADAOPT_INFEASIBLE_VERIFIED;
        solution.objective = INFINITY;
        solution.dual_bound = NAN;
        fill(x, 3, NAN);
        fill(row_dual, 2, NAN);
        fill(ray, 3, NAN);
        farkas[0] = 0.0;
        farkas[1] = 1.0;
        CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                               &verified) == ADAOPT_OK && verified == 1);
        farkas[1] = -1.0;
        CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                               &verified) == ADAOPT_OK && verified == 0);
        solution.farkas = NULL;
        CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                               &verified) == ADAOPT_OK && verified == 0);
        solution.farkas = farkas;
    }

    /* Unbounded: x and ray */
    problem = lp_problem();
    problem.num_rows = 0;
    solution.status = ADAOPT_UNBOUNDED_VERIFIED;
    fill(x, 3, 1.0);
    ray[0] = 0.0;
    ray[1] = 1.0;
    ray[2] = 0.0;
    fill(farkas, 2, NAN);
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 1);
    ray[1] = -1.0;
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 0);

    /* No answer to a problem that contradicts itself is right, though its
     * bounds may be less than a tolerance apart. */
    {
        const double lower[3] = {1.0, 0.0, 0.0};
        const double upper[3] = {1.0 - 1e-9, 0.0, 0.0};
        problem = lp_problem();
        problem.num_rows = 0;
        problem.lower = lower;
        problem.upper = upper;
        x[0] = 1.0;
        x[1] = 0.0;
        x[2] = 0.0;
        CHECK(adaopt_lp_certify(&problem, NULL, workspace, size, &solution)
              == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_INVALID_MODEL);
        CHECK(x[0] == 1.0);
        solution.status = ADAOPT_OPTIMAL_VERIFIED;
        solution.objective = -3.0;
        solution.dual_bound = -3.0;
        CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution,
                               &verified) == ADAOPT_OK && verified == 0);
    }
    free(workspace);
}

static void test_arguments(void)
{
    adaopt_problem problem = lp_problem();
    const size_t size = adaopt_lp_workspace_size(3, 2);
    char *workspace = allocate(size + 16);
    adaopt_solution solution;
    adaopt_tolerances tolerances = {1e-7, 1e-7, 1e-7};
    int32_t verified = -1;
    double cost[3] = {1.0, 1.0, 1.0};
    int offset;

    memset(&solution, 0, sizeof solution);
    solution.objective = 123.0;
    CHECK(adaopt_lp_solve(NULL, 200, NULL, workspace, size, &solution)
          == ADAOPT_NULL_POINTER);
    CHECK(adaopt_lp_solve(&problem, 200, NULL, NULL, size, &solution)
          == ADAOPT_NULL_POINTER);
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, NULL)
          == ADAOPT_NULL_POINTER);
    CHECK(adaopt_lp_verify(&problem, NULL, workspace, size, &solution, NULL)
          == ADAOPT_NULL_POINTER);
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size - 1,
                          &solution) == ADAOPT_WORKSPACE_TOO_SMALL);
    CHECK(adaopt_lp_solve(&problem, -1, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);

    problem.num_vars = 0;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_SIZE);
    problem.num_vars = ADAOPT_MAX_DIMENSION + 1;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_SIZE);
    problem.num_vars = 3;
    problem.num_rows = -1;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_SIZE);
    problem = lp_problem();
    problem.a = NULL;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_NULL_POINTER);
    problem = lp_problem();
    problem.sense = 2;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);

    problem = lp_problem();
    problem.cost = cost;
    cost[2] = NAN;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);
    cost[2] = INFINITY;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);
    cost[2] = 2.0 * ADAOPT_MAX_COEFFICIENT;
    CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);
    problem = lp_problem();
    tolerances.gap = 1.0;
    CHECK(adaopt_lp_solve(&problem, 200, &tolerances, workspace, size,
                          &solution) == ADAOPT_INVALID_VALUE);
    tolerances.gap = 1e-9;
    CHECK(solution.objective == 123.0);  /* nothing was written so far */

    /* A lower bound above its upper bound is a wrong model, not a wrong
     * call. */
    {
        const double lower[3] = {0.0, 5.0, 0.0};
        const double upper[3] = {1.0, 4.0, 1.0};
        problem.lower = lower;
        problem.upper = upper;
        CHECK(adaopt_lp_solve(&problem, 200, NULL, workspace, size,
                              &solution) == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_INVALID_MODEL);
    }

    /* A workspace needs no alignment. */
    problem = lp_problem();
    for (offset = 0; offset < 16; ++offset) {
        CHECK(adaopt_lp_solve(&problem, 200, &tolerances, workspace + offset,
                              size, &solution) == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
        CHECK(is_near(solution.objective, -22.0));
    }

    /* Sizes that are not possible */
    CHECK(adaopt_lp_workspace_size(0, 1) == 0);
    CHECK(adaopt_lp_workspace_size(1, -1) == 0);
    CHECK(adaopt_qp_workspace_size(-5, 1) == 0);
    CHECK(adaopt_mip_workspace_size(1, 1, 0) == 0);
    CHECK(adaopt_assignment_workspace_size(3, 2) == 0);
    CHECK(adaopt_flow_workspace_size(-1, 1) == 0);
    CHECK(adaopt_transportation_workspace_size(1048576, 1048576) == 0);
    CHECK(verified == -1);
    free(workspace);
}

/* minimize (x1 - 1)^2 + (x2 - 2.5)^2 (without its constant) subject to
 *   -x1 + 2 x2 <= 2,  x1 + 2 x2 <= 6,  x1 - 2 x2 <= 2,  x >= 0
 * The answer is (1.4, 1.7). */
static void test_qp(void)
{
    const double q[4] = {2.0, 0.0, 0.0, 2.0};
    const double bent[4] = {2.0, 0.0, 0.0, -2.0};
    double cost[2] = {-2.0, -5.0};
    const double a[6] = {-1.0, 2.0, 1.0, 2.0, 1.0, -2.0};
    const double row_max[3] = {2.0, 6.0, 2.0};
    const size_t size = adaopt_qp_workspace_size(2, 3);
    void *workspace = allocate(size);
    adaopt_problem problem;
    adaopt_solution solution;
    double x[2], row_dual[3], ray[2];
    int32_t verified = -1;

    memset(&problem, 0, sizeof problem);
    problem.num_vars = 2;
    problem.num_rows = 3;
    problem.cost = cost;
    problem.a = a;
    problem.row_max = row_max;
    memset(&solution, 0, sizeof solution);
    solution.x = x;
    solution.row_dual = row_dual;
    solution.ray = ray;

    /* A warm start without an answer before it is an ordinary one. */
    CHECK(adaopt_qp_solve(&problem, q, 1, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(is_near(x[0], 1.4) && is_near(x[1], 1.7));
    CHECK(is_near(solution.objective, -6.45));
    CHECK(is_near(row_dual[0], -0.8));

    cost[1] = -4.9;
    CHECK(adaopt_qp_solve(&problem, q, 1, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(is_near(x[0], 1.38) && is_near(x[1], 1.69));

    CHECK(adaopt_qp_verify(&problem, q, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 1);
    x[0] += 0.01;
    CHECK(adaopt_qp_verify(&problem, q, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 0);
    x[0] -= 0.01;
    CHECK(adaopt_qp_certify(&problem, q, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);

    CHECK(adaopt_qp_solve(&problem, bent, 0, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_NONCONVEX_OBJECTIVE);
    CHECK(2.0 * ray[0] * ray[0] - 2.0 * ray[1] * ray[1] < 0.0);
    CHECK(adaopt_qp_verify(&problem, bent, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 1);
    CHECK(adaopt_qp_verify(&problem, q, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 0);

    CHECK(adaopt_qp_solve(&problem, NULL, 0, 100, NULL, workspace, size,
                          &solution) == ADAOPT_NULL_POINTER);
    CHECK(adaopt_qp_solve(&problem, q, 2, 100, NULL, workspace, size,
                          &solution) == ADAOPT_INVALID_VALUE);
    free(workspace);
}

/* What a warm start does with a workspace that has changed since: the same as
 * an ordinary start. Each byte (or one in 41) is changed once alone, and once
 * the rest of the workspace is cleared from there. */
static void test_warm_start(void)
{
    const double q[4] = {2.0, 0.0, 0.0, 2.0};
    double cost[2] = {-2.0, -5.0};
    const double a[6] = {-1.0, 2.0, 1.0, 2.0, 1.0, -2.0};
    const double row_max[3] = {2.0, 6.0, 2.0};
    const size_t size = adaopt_qp_workspace_size(2, 3);
    char *workspace = allocate(size);
    adaopt_problem problem;
    adaopt_solution solution;
    double x[2];
    int32_t ordinary, warm;
    const size_t step = is_slow ? 41 : 1;
    size_t place;
    int trusted = 0, wrong = 0, is_cleared;

    memset(&problem, 0, sizeof problem);
    problem.num_vars = 2;
    problem.num_rows = 3;
    problem.cost = cost;
    problem.a = a;
    problem.row_max = row_max;
    memset(&solution, 0, sizeof solution);
    solution.x = x;
    CHECK(adaopt_qp_solve(&problem, q, 0, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    ordinary = solution.iterations;
    CHECK(adaopt_qp_solve(&problem, q, 1, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    warm = solution.iterations;
    CHECK(warm < ordinary);

    for (place = 0; place < size; place += step) {
        for (is_cleared = 0; is_cleared <= 1; ++is_cleared) {
            if (adaopt_qp_solve(&problem, q, 0, 100, NULL, workspace, size,
                                &solution) != ADAOPT_OK)
                ++wrong;
            if (is_cleared)
                memset(workspace + place, 0, size - place);
            else
                workspace[place] ^= 0x55;
            if (adaopt_qp_solve(&problem, q, 1, 100, NULL, workspace, size,
                                &solution) != ADAOPT_OK
                || solution.status != ADAOPT_OPTIMAL_VERIFIED
                || !is_near(x[0], 1.4) || !is_near(x[1], 1.7))
                ++wrong;
            if (!is_cleared)
                trusted += solution.iterations != ordinary;
        }
    }
    CHECK(wrong == 0);
    CHECK(trusted <= 15);   /* the bytes in front of an aligned address */

    /* Certify and verify leave no answer to start from. */
    CHECK(adaopt_qp_solve(&problem, q, 0, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    CHECK(adaopt_qp_certify(&problem, q, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(adaopt_qp_solve(&problem, q, 1, 100, NULL, workspace, size,
                          &solution) == ADAOPT_OK);
    CHECK(solution.iterations == ordinary);
    free(workspace);
}

/* x1^2 + 4 x1 x2 + x2^2 - 6 x1 - 2 x2 with all of its mixed term in one half
 * of the matrix, and a convex objective to be maximized: neither is a problem
 * of this kind, whatever the point is. */
static void test_qp_models(void)
{
    const double q[4] = {2.0, 4.0, 0.0, 2.0};
    const double flat[4] = {0.0, 0.0, 0.0, 0.0};
    const double cost[2] = {-6.0, -2.0};
    const double lower[2] = {-INFINITY, -INFINITY};
    const double upper[2] = {1.0, 1.0};
    const size_t size = adaopt_qp_workspace_size(2, 0);
    void *workspace = allocate(size);
    adaopt_problem problem;
    adaopt_solution solution;
    double x[2] = {1.0, 1.0};
    int32_t verified = -1;

    memset(&problem, 0, sizeof problem);
    problem.num_vars = 2;
    problem.cost = cost;
    problem.lower = lower;
    memset(&solution, 0, sizeof solution);
    solution.x = x;
    CHECK(adaopt_qp_certify(&problem, q, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_INVALID_MODEL);
    solution.status = ADAOPT_OPTIMAL_VERIFIED;
    solution.objective = -4.0;
    solution.dual_bound = -4.0;
    CHECK(adaopt_qp_verify(&problem, q, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 0);

    problem.lower = NULL;
    problem.upper = upper;
    CHECK(adaopt_qp_certify(&problem, flat, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(is_near(solution.objective, -8.0));
    CHECK(adaopt_qp_verify(&problem, flat, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 1);
    problem.sense = 1;
    CHECK(adaopt_qp_verify(&problem, flat, NULL, workspace, size, &solution,
                           &verified) == ADAOPT_OK && verified == 0);
    CHECK(adaopt_qp_certify(&problem, flat, NULL, workspace, size, &solution)
          == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_INVALID_MODEL);
    free(workspace);
}

/* A knapsack: values 10, 13, 7, 8, weights 5, 7, 4, 4, and room for 12. The
 * best are the first and the second. */
static void test_mip(void)
{
    const double cost[4] = {10.0, 13.0, 7.0, 8.0};
    const double upper[4] = {1.0, 1.0, 1.0, 1.0};
    const double a[4] = {5.0, 7.0, 4.0, 4.0};
    const double row_max[1] = {12.0};
    int32_t is_integer[4] = {1, 1, 1, 1};
    const size_t size = adaopt_mip_workspace_size(4, 1, 5);
    void *workspace = allocate(size);
    adaopt_problem problem;
    adaopt_mip_solution solution;
    double x[4];

    memset(&problem, 0, sizeof problem);
    problem.num_vars = 4;
    problem.num_rows = 1;
    problem.sense = 1;
    problem.cost = cost;
    problem.upper = upper;
    problem.a = a;
    problem.row_max = row_max;
    memset(&solution, 0, sizeof solution);
    solution.x = x;
    CHECK(adaopt_mip_solve(&problem, is_integer, 5, 1000, 1000, NULL,
                           workspace, size, &solution) == ADAOPT_OK);
    CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
    CHECK(is_near(solution.objective, 23.0));
    CHECK(x[0] == 1.0 && x[1] == 1.0 && x[2] == 0.0 && x[3] == 0.0);

    is_integer[1] = 7;
    CHECK(adaopt_mip_solve(&problem, is_integer, 5, 1000, 1000, NULL,
                           workspace, size, &solution)
          == ADAOPT_INVALID_VALUE);
    CHECK(adaopt_mip_solve(&problem, NULL, 5, 1000, 1000, NULL, workspace,
                           size, &solution) == ADAOPT_NULL_POINTER);
    CHECK(adaopt_mip_solve(&problem, is_integer, 0, 1000, 1000, NULL,
                           workspace, size, &solution)
          == ADAOPT_INVALID_SIZE);
    free(workspace);
}

static void test_flows(void)
{
    {
        const int64_t cost[6] = {4, 1, 3,
                                 2, 0, 5};
        int32_t col_of[2], row_of[3];
        int64_t row_price[2], col_price[3];
        const size_t size = adaopt_assignment_workspace_size(2, 3);
        void *workspace = allocate(size);
        adaopt_assignment problem;
        int64_t bound;
        int i, j;

        memset(&problem, 0, sizeof problem);
        problem.num_rows = 2;
        problem.num_cols = 3;
        problem.cost = cost;
        problem.col_of = col_of;
        problem.row_of = row_of;
        problem.row_price = row_price;
        problem.col_price = col_price;
        CHECK(adaopt_assignment_solve(&problem, workspace, size)
              == ADAOPT_OK);
        CHECK(problem.total == 3);
        CHECK(col_of[0] == 1 && col_of[1] == 0);
        CHECK(row_of[0] == 1 && row_of[1] == 0 && row_of[2] == -1);
        bound = 0;
        for (i = 0; i < 2; ++i) {
            for (j = 0; j < 3; ++j)
                CHECK(row_price[i] + col_price[j] <= cost[3 * i + j]);
            bound += row_price[i];
        }
        for (j = 0; j < 3; ++j) {
            CHECK(col_price[j] <= 0);
            bound += col_price[j];
        }
        CHECK(bound == 3);
        problem.num_rows = 4;
        CHECK(adaopt_assignment_solve(&problem, workspace, size)
              == ADAOPT_INVALID_SIZE);
        free(workspace);
    }
    {
        /* From node 0 to node 3, by way of 1 and 2 */
        int64_t supply[4] = {4, 0, 0, -4};
        const int32_t from[5] = {0, 0, 1, 1, 2};
        const int32_t to[5] = {1, 2, 2, 3, 3};
        const int64_t capacity[5] = {4, 2, 2, 3, 5};
        const int64_t cost[5] = {2, 2, 1, 3, 1};
        int64_t flow[5], potential[4];
        int32_t cut[4], verified = -1;
        const size_t size = adaopt_flow_workspace_size(4, 5);
        void *workspace = allocate(size);
        adaopt_network network;
        adaopt_flow_solution solution;

        network.num_nodes = 4;
        network.num_arcs = 5;
        network.supply = supply;
        network.from = from;
        network.to = to;
        network.capacity = capacity;
        network.cost = cost;
        memset(&solution, 0, sizeof solution);
        solution.flow = flow;
        solution.potential = potential;
        solution.cut = cut;
        CHECK(adaopt_flow_solve(&network, 100, workspace, size, &solution)
              == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
        CHECK(solution.total == 14);
        CHECK(flow[0] + flow[1] == 4 && flow[3] + flow[4] == 4);
        CHECK(adaopt_flow_verify(&network, workspace, size, &solution,
                                 &verified) == ADAOPT_OK && verified == 1);
        ++flow[2];
        CHECK(adaopt_flow_verify(&network, workspace, size, &solution,
                                 &verified) == ADAOPT_OK && verified == 0);

        supply[0] = 9;
        supply[3] = -9;
        CHECK(adaopt_flow_solve(&network, 100, workspace, size, &solution)
              == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_INFEASIBLE_VERIFIED);
        CHECK(adaopt_flow_verify(&network, workspace, size, &solution,
                                 &verified) == ADAOPT_OK && verified == 1);
        supply[0] = ADAOPT_MAX_FLOW + 1;
        CHECK(adaopt_flow_solve(&network, 100, workspace, size, &solution)
              == ADAOPT_INVALID_VALUE);
        supply[0] = 0;
        supply[3] = 0;
        network.num_nodes = 3;      /* the last arcs end at node 3 */
        CHECK(adaopt_flow_solve(&network, 100, workspace, size, &solution)
              == ADAOPT_INVALID_VALUE);
        memset(&network, 0, sizeof network);
        CHECK(adaopt_flow_solve(&network, 100, workspace, size, &solution)
              == ADAOPT_OK);
        CHECK(solution.status == ADAOPT_OPTIMAL_VERIFIED);
        CHECK(solution.total == 0);
        free(workspace);
    }
    {
        const int64_t cost[6] = {8, 6, 10,
                                 9, 12, 13};
        const int64_t supply[2] = {35, 50};
        const int64_t demand[3] = {45, 20, 15};
        int64_t shipped[6];
        const size_t size = adaopt_transportation_workspace_size(2, 3);
        void *workspace = allocate(size);
        adaopt_transportation problem;

        memset(&problem, 0, sizeof problem);
        problem.num_sources = 2;
        problem.num_destinations = 3;
        problem.cost = cost;
        problem.supply = supply;
        problem.demand = demand;
        problem.shipped = shipped;
        CHECK(adaopt_transportation_solve(&problem, 100, workspace, size)
              == ADAOPT_OK);
        CHECK(problem.status == ADAOPT_OPTIMAL_VERIFIED);
        CHECK(problem.total == 675);
        CHECK(shipped[0] + shipped[3] == 45);
        CHECK(shipped[1] + shipped[4] == 20);
        CHECK(shipped[2] + shipped[5] == 15);
        CHECK(shipped[0] + shipped[1] + shipped[2] <= 35);
        free(workspace);
    }
}

int test_c_api(int stop_at_failure, int slow_library)
{
    stops = stop_at_failure;
    is_slow = slow_library;
    CHECK(adaopt_version() == ADAOPT_API_VERSION);
    test_lp();
    test_certificates();
    test_arguments();
    test_qp();
    test_warm_start();
    test_qp_models();
    test_mip();
    test_flows();
    printf("C API: %d checks, %d failures\n", checks, failures);
    return failures;
}
