pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Certificates;
with Optimization.Types;
private with Optimization.Simplex;

--  Linear programs of a fixed size: the revised simplex method, with sparse
--  factors of the basis and with bounds on variables and rows handled
--  directly. The dual method comes first; if the basis does not allow that,
--  some costs are shifted for a while. The primal method does the rest.
--
--  All memory is in the workspace, which the caller declares: nothing is
--  allocated, and the stack use does not depend on the size of the problem.
--  A call ends after Max_Iterations pivots at the latest. Every answer has
--  passed its check in Optimization.Certificates: a rounding error can lead
--  to Numerical_Difficulties, but not to a wrong answer.
package Optimization.LP
  with SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   Infinity_Bound : constant := Types.Infinity_Bound;

   subtype Dense_Problem is Types.Dense_Problem;
   subtype Solve_Result is Types.Solution;

   --  The basis and its factors. It has the shape of the problem, and an
   --  initial value, so that a declaration is all that a caller needs.
   type Workspace
     (Num_Vars : Types.Index; Num_Rows : Types.Dimension) is private;

   --  The status says what was proved (docs/formulations.md):
   --    Optimal_Verified: X is feasible and the best, within Tolerance
   --    Infeasible_Verified: Farkas shows that no point is feasible
   --    Unbounded_Verified: X is feasible and Ray improves it without end
   --    Iteration_Limit, Numerical_Difficulties: nothing
   --    Invalid_Model: not Types.Is_Valid (Model)
   procedure Solve
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then Result.Num_Rows = Model.Num_Rows,
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance);

   --  The same from the basis that the last call with Work ended with, which
   --  takes few pivots if the bounds or the costs have changed a little. The
   --  matrix A must be the same as in that call; the answer is checked
   --  against Model as it is now in any case.
   procedure Solve_Again
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then Result.Num_Rows = Model.Num_Rows,
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance);

   --  What the status of an answer claims has passed its check.
   function Is_Proved
     (Model     : Dense_Problem;
      Result    : Solve_Result;
      Tolerance : Types.Tolerances) return Boolean
   is
     (case Result.Status is
        when Optimal_Verified    =>
          Certificates.Verify_LP_Optimal (Model, Result, Tolerance),
        when Infeasible_Verified =>
          Certificates.Verify_Infeasible (Model, Result, Tolerance),
        when Unbounded_Verified  =>
          Certificates.Verify_Unbounded (Model, Result, Tolerance),
        when Invalid_Model       => not Types.Is_Valid (Model),
        when Iteration_Limit | Numerical_Difficulties => True,
        when Feasible_Suboptimal | Nonconvex_Objective => False)
   with
     Global => null,
     Pre    => Types.Same_Shape (Model, Result);

private

   type Workspace
     (Num_Vars : Types.Index; Num_Rows : Types.Dimension) is
   record
      Core : Simplex.State (Num_Vars, Num_Rows);
   end record;

end Optimization.LP;
