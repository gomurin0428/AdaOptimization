// The part of src/c_api/ada_optimization.h that this test uses, for .NET.
// Copy it into a project and extend it as needed: the structs have the layout
// of those in the header.

using System.Runtime.InteropServices;

namespace AdaOptimization;

public enum Result
{
    Ok = 0,
    NullPointer = 1,
    InvalidSize = 2,
    InvalidValue = 3,
    WorkspaceTooSmall = 4,
    InternalError = 5,
}

public enum Status
{
    OptimalVerified = 0,
    FeasibleSuboptimal = 1,
    InfeasibleVerified = 2,
    UnboundedVerified = 3,
    IterationLimit = 4,
    NumericalDifficulties = 5,
    NonconvexObjective = 6,
    InvalidModel = 7,
}

[StructLayout(LayoutKind.Sequential)]
public unsafe struct Problem
{
    public int NumVars;
    public int NumRows;
    public int Sense;
    public int Reserved;
    public double* Cost;
    public double* Lower;
    public double* Upper;
    public double* A;
    public double* RowMin;
    public double* RowMax;
}

[StructLayout(LayoutKind.Sequential)]
public unsafe struct Solution
{
    public Status Status;
    public int Iterations;
    public int CanContinue;
    public int Reserved;
    public double Objective;
    public double DualBound;
    public double* X;
    public double* RowDual;
    public double* Farkas;
    public double* Ray;
}

[StructLayout(LayoutKind.Sequential)]
public unsafe struct Assignment
{
    public int NumRows;
    public int NumCols;
    public long* Cost;
    public long Total;
    public int* ColOf;
    public int* RowOf;
    public long* RowPrice;
    public long* ColPrice;
}

public static unsafe class Native
{
    // .NET adds the ending for the system: .dll, .so or .dylib.
    private const string Library = "libadaoptimization";

    // ADAOPT_API_VERSION of the header that the declarations here follow
    public const int ApiVersion = 2;

    [DllImport(Library, EntryPoint = "adaopt_version",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern int Version();

    [DllImport(Library, EntryPoint = "adaopt_lp_workspace_size",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern nuint LpWorkspaceSize(int numVars, int numRows);

    [DllImport(Library, EntryPoint = "adaopt_lp_solve",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern Result LpSolve(
        Problem* problem, int maxIterations, void* tolerances,
        void* workspace, nuint workspaceSize, Solution* solution);

    [DllImport(Library, EntryPoint = "adaopt_lp_continue",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern Result LpContinue(
        Problem* problem, int maxIterations, void* tolerances,
        void* workspace, nuint workspaceSize, Solution* solution);

    [DllImport(Library, EntryPoint = "adaopt_lp_verify",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern Result LpVerify(
        Problem* problem, void* tolerances, void* workspace,
        nuint workspaceSize, Solution* solution, int* verified);

    [DllImport(Library, EntryPoint = "adaopt_qp_workspace_size",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern nuint QpWorkspaceSize(int numVars, int numRows);

    [DllImport(Library, EntryPoint = "adaopt_qp_solve",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern Result QpSolve(
        Problem* problem, double* q, int warmStart, int maxIterations,
        void* tolerances, void* workspace, nuint workspaceSize,
        Solution* solution);

    [DllImport(Library, EntryPoint = "adaopt_assignment_workspace_size",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern nuint AssignmentWorkspaceSize(
        int numRows, int numCols);

    [DllImport(Library, EntryPoint = "adaopt_assignment_solve",
               CallingConvention = CallingConvention.Cdecl)]
    public static extern Result AssignmentSolve(
        Assignment* problem, void* workspace, nuint workspaceSize);
}
