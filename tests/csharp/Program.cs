// The C API from .NET: a linear program, a quadratic program and an
// assignment, also from several threads at the same time, and a linear program
// that is cancelled and taken up again.

using AdaOptimization;

int checks = 0, failures = 0;

void Check(bool condition, string what)
{
    Interlocked.Increment(ref checks);
    if (!condition)
    {
        Interlocked.Increment(ref failures);
        Console.WriteLine($"FAILED: {what}");
    }
}

static bool IsNear(double a, double b) => Math.Abs(a - b) <= 1e-6;

// minimize -3 x1 - 2 x2 - 4 x3
//   x1 + x2 + 2 x3 <= 8,  2 x1 + 3 x3 <= 12,  x >= 0
unsafe void TestLinearProgram(double scale)
{
    double[] cost = [-3 * scale, -2 * scale, -4 * scale];
    double[] a = [1, 1, 2, 2, 0, 3];
    double[] rowMax = [8, 12];
    double[] x = new double[3], rowDual = new double[2];
    byte[] workspace = new byte[Native.LpWorkspaceSize(3, 2)];
    int verified = -1;

    fixed (double* costs = cost, matrix = a, limits = rowMax)
    fixed (double* point = x, duals = rowDual)
    fixed (byte* memory = workspace)
    {
        Problem problem = new()
        {
            NumVars = 3, NumRows = 2, Cost = costs, A = matrix,
            RowMax = limits,
        };
        Solution solution = new() { X = point, RowDual = duals };
        nuint size = (nuint)workspace.Length;
        Check(Native.LpSolve(&problem, 200, null, memory, size, &solution)
              == Result.Ok, "the call of the LP solver");
        Check(solution.Status == Status.OptimalVerified, "the LP's status");
        Check(IsNear(solution.Objective, -22 * scale), "the LP's objective");
        Check(IsNear(x[0], 6) && IsNear(x[1], 2) && IsNear(x[2], 0),
              "the LP's solution");
        Check(IsNear(rowDual[0], -2 * scale), "the LP's dual values");
        Check(Native.LpVerify(&problem, null, memory, size, &solution,
                              &verified) == Result.Ok && verified == 1,
              "the LP's certificate");
        x[0] = 5;
        Check(Native.LpVerify(&problem, null, memory, size, &solution,
                              &verified) == Result.Ok && verified == 0,
              "a wrong LP solution");
        Check(Native.LpSolve(&problem, 200, null, null, size, &solution)
              == Result.NullPointer, "a null pointer");
    }
}

// Goes on, one step at a time, until the solver is done or somebody cancels
// the token: here, this function itself does so after some calls. Returns the
// steps that it took.
unsafe int GoOn(Problem* problem, byte* memory, nuint size, Solution* solution,
                CancellationTokenSource source, int calls)
{
    int steps = 0;
    while (solution->CanContinue == 1 && !source.Token.IsCancellationRequested)
    {
        Check(Native.LpContinue(problem, 1, null, memory, size, solution)
              == Result.Ok, "a call that goes on");
        steps += solution->Iterations;
        if (--calls == 0)
            source.Cancel();
    }
    return steps;
}

// The same problem, cancelled and taken up again. With
// new CancellationTokenSource(TimeSpan.FromMilliseconds(5)), there would be a
// time limit.
unsafe void TestCancellation()
{
    double[] cost = [-3, -2, -4], a = [1, 1, 2, 2, 0, 3], rowMax = [8, 12];
    double[] x = new double[3];
    byte[] workspace = new byte[Native.LpWorkspaceSize(3, 2)];

    fixed (double* costs = cost, matrix = a, limits = rowMax, point = x)
    fixed (byte* memory = workspace)
    {
        Problem problem = new()
        {
            NumVars = 3, NumRows = 2, Cost = costs, A = matrix,
            RowMax = limits,
        };
        Solution solution = new() { X = point };
        nuint size = (nuint)workspace.Length;
        using CancellationTokenSource first = new(), second = new();

        Check(Native.LpSolve(&problem, 200, null, memory, size, &solution)
              == Result.Ok && solution.CanContinue == 0, "a call without end");
        int steps = solution.Iterations;
        Check(steps >= 2, "a problem of several steps");

        Check(Native.LpSolve(&problem, 0, null, memory, size, &solution)
              == Result.Ok, "a call without a step");
        Check(GoOn(&problem, memory, size, &solution, first, 1) == 1
              && solution.CanContinue == 1, "a cancelled solve");
        Check(solution.Status == Status.FeasibleSuboptimal
              && solution.Objective > -22 && x[0] + x[1] + 2 * x[2] < 8.001
              && 2 * x[0] + 3 * x[2] < 12.001, "the point at that time");
        Check(GoOn(&problem, memory, size, &solution, second, 1000)
              == steps - 1, "the steps after that");
        Check(solution.Status == Status.OptimalVerified
              && IsNear(solution.Objective, -22), "the answer in the end");
    }
}

// minimize x1^2 + x2^2 - 2 x1 - 6 x2,  x1 + x2 <= 2,  x >= 0
unsafe void TestQuadraticProgram()
{
    double[] q = [2, 0, 0, 2], cost = [-2, -6], a = [1, 1], rowMax = [2];
    double[] x = new double[2];
    byte[] workspace = new byte[Native.QpWorkspaceSize(2, 1)];

    fixed (double* matrix = q, costs = cost, rows = a, limits = rowMax)
    fixed (double* point = x)
    fixed (byte* memory = workspace)
    {
        Problem problem = new()
        {
            NumVars = 2, NumRows = 1, Cost = costs, A = rows, RowMax = limits,
        };
        Solution solution = new() { X = point };
        Check(Native.QpSolve(&problem, matrix, 0, 100, null, memory,
                             (nuint)workspace.Length, &solution)
              == Result.Ok, "the call of the QP solver");
        Check(solution.Status == Status.OptimalVerified, "the QP's status");
        Check(IsNear(x[0], 0) && IsNear(x[1], 2), "the QP's solution");
        Check(IsNear(solution.Objective, -8), "the QP's objective");
    }
}

unsafe void TestAssignment()
{
    long[] cost = [4, 1, 3, 2, 0, 5, 3, 2, 2];
    int[] colOf = new int[3];
    byte[] workspace = new byte[Native.AssignmentWorkspaceSize(3, 3)];

    fixed (long* costs = cost)
    fixed (int* columns = colOf)
    fixed (byte* memory = workspace)
    {
        Assignment problem = new()
        {
            NumRows = 3, NumCols = 3, Cost = costs, ColOf = columns,
        };
        Check(Native.AssignmentSolve(&problem, memory,
                                     (nuint)workspace.Length) == Result.Ok,
              "the call of the assignment solver");
        Check(problem.Total == 5, "the assignment's total");
        Check(colOf is [1, 0, 2], "the assignment");
    }
}

// .NET makes this exception from a signal of the processor, on Linux from
// SIGSEGV. It must still get that one once the library has been loaded.
void TestNullReference()
{
    int[]? nothing = null;
    bool caught = false;
    try
    {
        Console.WriteLine(nothing![0]);
    }
    catch (NullReferenceException)
    {
        caught = true;
    }
    Check(caught, "a NullReferenceException after a call");
}

Check(Native.Version() == Native.ApiVersion, "the version");
TestNullReference();
TestLinearProgram(1);
TestCancellation();
TestQuadraticProgram();
TestAssignment();

// There is no global state: every thread has a workspace of its own.
Parallel.For(0, 200, i => TestLinearProgram(1 + i % 7));

Console.WriteLine($"C#: {checks} checks, {failures} failures");
return failures == 0 ? 0 : 1;
