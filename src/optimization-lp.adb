pragma Ada_2022;

package body Optimization.LP
  with SPARK_Mode
is
   use Optimization.Tableau;
   use Optimization.Types;

   function Same_Size
     (Model : Dense_Problem; Work : Workspace) return Boolean
   is
     (Work.Num_Vars = Model.Num_Vars and then Work.Num_Rows = Model.Num_Rows)
   with Global => null;

   --  The basis of the rows
   procedure Start (Model : Dense_Problem; Work : in out Workspace)
   with
     Global => null,
     Pre    => Same_Size (Model, Work),
     Post   => Is_Dictionary (Work.Core)
   is
   begin
      Set_Scales (Model, Work.Core);
      Tableau.Start (Model, Work.Core);
   end Start;

   --  Optimizes from the dictionary in Work and checks the answer. If that
   --  fails, or if rounding misled the method, the dictionary is computed
   --  again and the method goes on from there with another tolerance.
   procedure Continue
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : in out Solve_Result;
      Max_Iterations : Natural;
      Slack          : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Dictionary (Work.Core)
       and then Same_Shape (Model, Result)
       and then Result.Iterations = 0,
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Slack)
   is
      Sign   : constant Number :=
        (if Model.Sense = Minimize then 1.0 else -1.0);
      Ending : Outcome;
      Count  : Natural := 0;
   begin
      Set_Costs (Model, Work.Core);
      for Tightness in Positive range 1 .. 4 loop
         pragma Loop_Invariant (Is_Dictionary (Work.Core));
         pragma Loop_Invariant (Count <= Max_Iterations);
         Run
           (Model, Work.Core,
            (case Tightness is
               when 1 | 2 => 1.0E-9, when 3 => 1.0E-11, when others => 1.0E-7),
            Max_Iterations, Count, Ending);
         Clear (Result, Numerical_Difficulties, Count);
         case Ending is
            when Optimal =>
               Get_Multipliers
                 (Model, Work.Core, Sign / Work.Core.Cost_Scale,
                  Result.Row_Dual);
               Get_Point (Model, Work.Core, Result.X);
               Certificates.Certify (Model, Result, Slack);
               if Result.Status = Optimal_Verified then
                  return;
               end if;

            when Infeasible =>
               Get_Multipliers (Model, Work.Core, 1.0, Result.Farkas);
               Result.Status := Infeasible_Verified;
               if Certificates.Verify_Infeasible (Model, Result, Slack) then
                  return;
               end if;

            when Unbounded =>
               Get_Ray (Model, Work.Core, Result.Ray);
               Get_Point (Model, Work.Core, Result.X);
               Result.Status := Unbounded_Verified;
               if Certificates.Verify_Unbounded (Model, Result, Slack) then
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
      Slack          : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Clear (Result, Invalid_Model, 0);
      if Is_Valid (Model) then
         Start (Model, Work);
         Continue (Model, Work, Result, Max_Iterations, Slack);
      end if;
   end Solve;

   procedure Solve_Again
     (Model          : Dense_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Slack          : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Clear (Result, Invalid_Model, 0);
      if Is_Valid (Model) then
         if not Work.Core.Is_Loaded or else not Is_Dictionary (Work.Core) then
            Start (Model, Work);
         end if;
         Continue (Model, Work, Result, Max_Iterations, Slack);
      end if;
   end Solve_Again;

end Optimization.LP;
