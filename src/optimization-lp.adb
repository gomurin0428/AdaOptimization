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

   --  Optimizes from the basis in Work and checks the answer. If that fails,
   --  or if rounding misled the method, the factors are computed again and the
   --  method goes on from there, in the end with another tolerance and without
   --  the dual method.
   procedure Continue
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
   is
      Sign   : constant Number :=
        (if Model.Sense = Minimize then 1.0 else -1.0);
      Ending : Outcome;
      Count  : Natural := 0;
   begin
      Set_Costs (Model, Work.Core);
      for Tightness in Positive range 1 .. 4 loop
         pragma Loop_Invariant (Count <= Max_Iterations);
         Run
           (Model, Work.Core, Pass_Tolerance (Tightness, Tolerance),
            Gap => Tolerance.Gap, Use_Dual => Tightness <= 2,
            Max_Iterations => Max_Iterations, Count => Count,
            Ending => Ending);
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

            when Stopped =>
               Result.Status := Iteration_Limit;
               return;

            when Failed =>
               null;
         end case;
         Refactor (Model, Work.Core);
      end loop;
      Clear (Result, Numerical_Difficulties, Count);
   end Continue;

   procedure Solve
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Clear (Result, Invalid_Model, 0);
      if Is_Valid (Model) then
         Start (Model, Work.Core);
         Continue (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
   end Solve;

   procedure Solve_Again
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Clear (Result, Invalid_Model, 0);
      if Is_Valid (Model) then
         if not Work.Core.Is_Loaded then
            Start (Model, Work.Core);
         end if;
         Continue (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
   end Solve_Again;

end Optimization.LP;
