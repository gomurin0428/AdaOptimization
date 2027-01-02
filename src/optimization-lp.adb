pragma Ada_2022;

with Optimization.Tableau;

package body Optimization.LP
  with SPARK_Mode
is
   use Optimization.Simplex;
   use Optimization.Tableau;
   use Optimization.Types;

   function Same_Size
     (Model : Dense_Problem; Work : Workspace) return Boolean
   is
     (Work.Num_Vars = Model.Num_Vars and then Work.Num_Rows = Model.Num_Rows)
   with Global => null;

   --  After a stop: the point that the method has got to, if it is feasible
   procedure Show_Progress
     (Model     : Dense_Problem;
      Work      : Workspace;
      Result    : in out Solve_Result;
      Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Same_Shape (Model, Result),
     Post   => Result.Status in Feasible_Suboptimal | Iteration_Limit
       and then Result.Iterations = Result.Iterations'Old
       and then Is_Proved (Model, Result, Tolerance)
   is
      Count : constant Natural := Result.Iterations;
   begin
      Result.Status := Iteration_Limit;
      if Has_Point (Work.Core) then
         Show_Point (Model, Work.Core, Result.X);
         Result.Objective := Certificates.Objective_Of (Model, Result.X);
         Result.Dual_Bound := Unknown_Bound (Model.Sense);
         Result.Status := Feasible_Suboptimal;
         if not Is_Proved (Model, Result, Tolerance) then
            Clear (Result, Iteration_Limit, Count);
         end if;
      end if;
   end Show_Progress;

   --  Optimizes from the basis in Work and checks the answer. If that fails,
   --  or if rounding misled the method, the factors are computed again and the
   --  method goes on from there, in the end with another tolerance and without
   --  the dual method. If the last call stopped, the first pass is what was
   --  left of its last one.
   --
   --  A way without an end leads from every feasible point. The one where the
   --  method found it may be so far away that rounding errors hide whether it
   --  is one. Then the first point on the way is the proof if that is nearer,
   --  and if not, the method begins again with the basis of the rows.
   procedure Optimize
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : in out Solve_Result;
      Max_Iterations : Natural;
      Tolerance      : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Same_Shape (Model, Result),
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit)
   is
      Sign   : constant Number :=
        (if Model.Sense = Minimize then 1.0 else -1.0);
      Ending : Outcome;
      Count  : Natural := 0;
   begin
      Work.Core.Col_Noise := Col_Noise (Tolerance);
      for Pass in Work.Pass .. Passes loop
         pragma Loop_Invariant (Count <= Max_Iterations);
         Work.Pass := Pass;
         Run
           (Model, Work.Core, Pass_Tolerance (Pass, Tolerance),
            Gap => Tolerance.Gap, Use_Dual => Pass <= 2,
            Max_Iterations => Max_Iterations, First => Work.First,
            Count => Count, Ending => Ending);
         Clear (Result, Numerical_Difficulties, Count);
         case Ending is
            when Optimal =>
               Get_Multipliers
                 (Work.Core, Sign / Work.Core.Cost_Scale, Result.Row_Dual);
               Get_Point (Model, Work.Core, Result.X);
               Certificates.Certify (Model, Result, Tolerance);
               if Result.Status = Optimal_Verified then
                  return;
               end if;

            when Infeasible =>
               Get_Multipliers (Work.Core, 1.0, Result.Farkas);
               Result.Status := Infeasible_Verified;
               if Certificates.Verify_Infeasible (Model, Result, Tolerance)
               then
                  return;
               end if;

            when Unbounded =>
               Get_Ray (Model, Work.Core, Result.Ray);
               Get_Point (Model, Work.Core, Result.X);
               Result.Status := Unbounded_Verified;
               if Certificates.Verify_Unbounded (Model, Result, Tolerance) then
                  return;
               end if;
               Result.X := Work.First;
               if Certificates.Verify_Unbounded (Model, Result, Tolerance) then
                  return;
               end if;

            when Stopped =>
               Show_Progress (Model, Work, Result, Tolerance);
               return;

            when Failed =>
               null;
         end case;
         pragma Assert (not Is_Stopped (Work));
         if Ending = Unbounded
           and then not Certificates.Verify_Feasible
                          (Model, Work.First, Tolerance.Primal)
         then
            Start (Model, Work.Core);
         else
            Refactor (Model, Work.Core);
         end if;
         pragma Assert (not Is_Stopped (Work));
      end loop;
      Clear (Result, Numerical_Difficulties, Count);
   end Optimize;

   --  From the basis in Work, or from that of the rows
   procedure Begin_Anew
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural;
      Tolerance      : Tolerances;
      Keep_Basis     : Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, Work)
       and then Result.Num_Vars = Model.Num_Vars
       and then Result.Num_Rows = Model.Num_Rows,
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit)
   is
   begin
      Clear (Result, Invalid_Model, 0);
      Work.Pass := 1;
      Forget (Work.Core);
      if Is_Valid (Model) then
         if not Keep_Basis or else not Work.Core.Is_Loaded then
            Start (Model, Work.Core);
         end if;
         Optimize (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
   end Begin_Anew;

   procedure Solve
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Begin_Anew
        (Model, Work, Result, Max_Iterations, Tolerance, Keep_Basis => False);
   end Solve;

   procedure Solve_Again
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Begin_Anew
        (Model, Work, Result, Max_Iterations, Tolerance, Keep_Basis => True);
   end Solve_Again;

   procedure Continue
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      if Is_Stopped (Work) and then Is_Valid (Model) then
         Clear (Result, Invalid_Model, 0);
         Optimize (Model, Work, Result, Max_Iterations, Tolerance);
      else
         Solve_Again (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
   end Continue;

end Optimization.LP;
