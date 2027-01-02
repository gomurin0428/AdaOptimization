pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Certificates;
with Optimization.Types;
private with Optimization.Tableau;

--  Convex quadratic programs of a fixed size: a primal active-set method on
--  the dictionary that Optimization.LP uses, with a dense factor of the
--  objective in the variables that are free to move.
--
--  All memory is in the workspace, which the caller declares: nothing is
--  allocated, and the stack use does not depend on the size of the problem.
--  A call ends after Max_Iterations steps at the latest. Every answer has
--  passed its check in Optimization.Certificates.
--
--  The objective must be convex, that is, Q positive semidefinite. Where it
--  clearly is not, the answer is a direction that shows it. If Q misses this
--  by no more than rounding errors do, that goes unnoticed, and an answer is
--  only known to satisfy the Karush-Kuhn-Tucker conditions.
package Optimization.QP
  with SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   Infinity_Bound : constant := Types.Infinity_Bound;

   subtype Quadratic_Problem is Types.Quadratic_Problem;
   subtype Solve_Result is Types.Solution;

   --  It has the shape of the problem, and an initial value, so that a
   --  declaration is all that a caller needs.
   type Workspace
     (Num_Vars : Types.Index; Num_Rows : Types.Dimension) is private;

   --  The status says what was proved (docs/formulations.md):
   --    Optimal_Verified: X satisfies the Karush-Kuhn-Tucker conditions
   --      within Tolerance; for a convex objective it is the best there is
   --    Infeasible_Verified: Farkas shows that no point is feasible
   --    Unbounded_Verified: X is feasible and Ray improves it without end
   --    Nonconvex_Objective: the objective curves down along Ray
   --    Feasible_Suboptimal: X is feasible, but Max_Iterations ended the
   --      search for the best point
   --    Iteration_Limit: the same before there was a feasible point
   --    Numerical_Difficulties: nothing
   --    Invalid_Model: not Types.Is_Valid (Model)
   procedure Solve
     (Model          : Quadratic_Problem;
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
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit);

   --  The same from the bounds that held at the answer of the last call with
   --  Work, which takes few steps if the problem has changed a little, as
   --  from one sampling instant of a controller to the next. The matrix A
   --  must be the same as in that call; the answer is checked against Model
   --  as it is now in any case.
   procedure Solve_Again
     (Model          : Quadratic_Problem;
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
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit);

   --  Max_Iterations ended the last call with Work, and Continue goes on from
   --  there.
   function Is_Stopped (Work : Workspace) return Boolean
   with Global => null;

   --  Goes on where the last call with Work stopped, with the steps that would
   --  have come next. The answer is the same in however many parts it is
   --  found, so the caller can look at a clock between two of them, or at a
   --  flag that says to stop:
   --
   --    Solve (Model, Work, Result, Max_Iterations => 100);
   --    while Is_Stopped (Work) and then Clock < Deadline loop
   --       Continue (Model, Work, Result, Max_Iterations => 100);
   --    end loop;
   --
   --  Once there is a feasible point, Result.X is one after every part. It
   --  gets better from part to part, unless rounding errors make the method
   --  start again. Result.Iterations are the steps of this call alone. Model
   --  and Tolerance must be those of the call that stopped; the answer is
   --  checked against them in any case. If no call stopped, this is the same
   --  as Solve_Again.
   procedure Continue
     (Model          : Quadratic_Problem;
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
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit);

   --  What the status of an answer claims has passed its check.
   function Is_Proved
     (Model     : Quadratic_Problem;
      Result    : Solve_Result;
      Tolerance : Types.Tolerances) return Boolean
   is
     (case Result.Status is
        when Optimal_Verified    =>
          Certificates.Verify_QP_Optimal (Model, Result, Tolerance),
        when Infeasible_Verified =>
          Certificates.Verify_Infeasible (Model.Linear, Result, Tolerance),
        when Unbounded_Verified  =>
          Certificates.Verify_Unbounded
            (Model, Result.X, Result.Ray, Tolerance),
        when Nonconvex_Objective =>
          Certificates.Verify_Nonconvex (Model, Result.Ray),
        when Feasible_Suboptimal =>
          Certificates.Verify_Feasible
            (Model.Linear, Result.X, Tolerance.Primal)
          and then
          Certificates.Verify_Objective
            (Model, Result.X, Result.Objective, Tolerance.Gap)
          and then
          Result.Dual_Bound = Types.Unknown_Bound (Model.Linear.Sense),
        when Invalid_Model       => not Types.Is_Valid (Model),
        when Iteration_Limit | Numerical_Difficulties => True)
   with
     Global => null,
     Pre    => Types.Same_Shape (Model.Linear, Result);

private
   use Types;

   --  How often a solver tries again until its answer proves right
   Passes : constant := 4;

   --  After this many full steps in a row, what is left of the slopes of the
   --  free variables is a rounding error.
   Enough : constant := 3;

   --  Whether Run begins anew, or goes on with one of its two parts: the way
   --  to a feasible point, and the one from there to the best point
   type Stage_Name is (At_Start, To_A_Point, To_The_Best);

   subtype Correction_Count is Natural range 0 .. 4;

   --  What the second part knows besides the rest of the workspace. Run leaves
   --  it there if it stops at its limit, and goes on from there the next time,
   --  with the steps that would have come next.
   type Progress is record
      Stage       : Stage_Name := At_Start;

      --  Steps in a row that did not get any further
      Idle        : Natural := 0;

      --  The values and the slopes come from the dictionary and from the
      --  problem, and not from those before a step.
      Is_Fresh    : Boolean := True;

      --  The free variables that full steps have settled: all of them in a
      --  step to the lowest point, and one in a step along a way that Is_Flat
      Settled     : Natural range 0 .. (Enough + 1) * Index'Last := 0;

      --  How often Look_Closely may still find another way, and how often it
      --  has found one for the free variables alone
      Chances     : Natural := 0;
      Corrections : Correction_Count := 0;

      --  How large the rounding errors of the slopes can be, and which slopes
      --  count as zero
      Noise, Here : Tableau.Small_Number := 0.0;

      --  A step comes next. Otherwise it is still open what does.
      Is_Chosen   : Boolean := False;
   end record;

   --  Core.Price is what a unit of each column adds to the objective at the
   --  present values, times Core.Cost_Scale, and H how this changes with the
   --  columns: the second derivatives of the objective in the variables
   --  outside the basis. Those of them that are Between their bounds, or have
   --  none, are free. Free (1 .. Num_Free) are their columns, and
   --  L * Pivot * L' = H of these columns, as far as Num_Factored of them. A
   --  free variable that adds no curvature to that of the ones before it has
   --  the pivot zero, and a column of zeros in L.
   type Workspace
     (Num_Vars : Types.Index; Num_Rows : Types.Dimension) is
   record
      Core         : Tableau.Dictionary (Num_Vars, Num_Rows);
      H, L         : Tableau.Number_Matrix (1 .. Num_Vars, 1 .. Num_Vars) :=
        [others => [others => 0.0]];
      Pivot        : Tableau.Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Free         : Index_Vector (1 .. Num_Vars) := [others => 1];
      Num_Free     : Dimension := 0;
      Num_Factored : Dimension := 0;

      --  Room for the solution of a system of equations, and for a point
      Part         : Tableau.Number_Vector (1 .. Num_Vars) := [others => 0.0];
      X            : Vector (1 .. Num_Vars) := [others => 0.0];

      --  The first feasible point of the last pass
      First        : Vector (1 .. Num_Vars) := [others => 0.0];

      --  What counts as a rounding error: numbers of the point up to this
      --  part of the largest one, and slopes up to this size
      Dust         : Tableau.Small_Number := 0.0;
      Least_Slope  : Tableau.Small_Number := 0.0;

      --  The pass that the last call stopped in, and where it was there
      Pass         : Positive range 1 .. Passes := 1;
      Now          : Progress;
   end record;

   function Is_Stopped (Work : Workspace) return Boolean is
     (Work.Now.Stage /= At_Start);

end Optimization.QP;
