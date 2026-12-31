pragma Ada_2022;

with Optimization.QP;
with Optimization.Types;
with Sample_Problems;
with Test_Support;

--  The active-set method for convex quadratic programs
package body QP_Tests is
   use Optimization;
   use Optimization.Types;
   use Sample_Problems;
   use Test_Support;

   No_Bound : constant := Infinity_Bound;

   procedure Expect
     (Name      : String;
      Model     : Quadratic_Problem;
      Status    : Solve_Status;
      Objective : Long_Float := 0.0)
   is
      Work   : QP.Workspace (Model.Num_Vars, Model.Num_Rows);
      Result : QP.Solve_Result (Model.Num_Vars, Model.Num_Rows);
   begin
      QP.Solve (Model, Work, Result);
      Check (Result.Status = Status,
             Name & ": " & Result.Status'Image & ", not " & Status'Image);
      if Status = Optimal_Verified then
         Check
           (abs (Result.Objective - Objective)
              <= 1.0E-7 * Long_Float'Max (1.0, abs Objective),
            Name & ": a value of" & Result.Objective'Image & ", not"
            & Objective'Image);
      end if;
   end Expect;

   function Value (Model : Quadratic_Problem; X : Vector) return Long_Float
   is
      Sum : Long_Float := 0.0;
   begin
      for I in X'Range loop
         Sum := Sum + Model.Linear.Cost (I) * X (I);
         for J in X'Range loop
            Sum := Sum + 0.5 * Model.Q (I, J) * X (I) * X (J);
         end loop;
      end loop;
      return Sum;
   end Value;

   procedure Test_Known is
      Model : Quadratic_Problem (2, 1);
   begin
      --  The point of X (1) + X (2) = 1 that is nearest to (0, 0)
      Model.Q := [[2.0, 0.0], [0.0, 2.0]];
      Model.Linear.Lower := [-No_Bound, -No_Bound];
      Model.Linear.A := [[1.0, 1.0]];
      Model.Linear.Row_Min := [1.0];
      Model.Linear.Row_Max := [1.0];
      Expect ("nearest point", Model, Optimal_Verified, 0.5);

      --  With a bound in the way: (0.2, 0.8)
      Model.Linear.Upper (1) := 0.2;
      Expect ("nearest point within a bound", Model, Optimal_Verified, 0.68);

      --  Two bounds that leave nothing
      Model.Linear.Upper (2) := 0.7;
      Expect ("no point", Model, Infeasible_Verified);

      --  Without curvature: a linear program
      Model.Q := [[0.0, 0.0], [0.0, 0.0]];
      Model.Linear.Lower := [0.0, 0.0];
      Model.Linear.Upper := [No_Bound, No_Bound];
      Model.Linear.Cost := [1.0, 3.0];
      Expect ("a linear program", Model, Optimal_Verified, 1.0);

      --  (X (1) - X (2)) ** 2 is flat along (1, 1).
      Model.Q := [[2.0, -2.0], [-2.0, 2.0]];
      Model.Linear.Cost := [-1.0, -1.0];
      Model.Linear.Row_Min := [-No_Bound];
      Model.Linear.Row_Max := [No_Bound];
      Expect ("down a valley", Model, Unbounded_Verified);
      Model.Linear.Row_Max := [6.0];
      Expect ("down a valley to a row", Model, Optimal_Verified, -6.0);

      --  Not convex, although each variable by itself is
      Model.Q := [[1.0, 2.0], [2.0, 1.0]];
      Expect ("a saddle", Model, Nonconvex_Objective);
      Model.Q := [[1.0, 0.0], [0.0, -1.0]];
      Expect ("a ridge", Model, Nonconvex_Objective);

      --  Not a matrix that the solver takes
      Model.Q := [[1.0, 0.5], [0.0, 1.0]];
      Expect ("not symmetric", Model, Invalid_Model);
      Model.Q := [[1.0, 0.0], [0.0, 1.0]];
      Model.Linear.Sense := Maximize;
      Expect ("not a minimization", Model, Invalid_Model);
      Model.Linear.Sense := Minimize;
      Model.Linear.Upper (1) := -1.0;
      Expect ("bounds that contradict each other", Model, Invalid_Model);
      declare
         Wide    : constant Matrix (1 .. 1, 1 .. 2) := [others => [1.0, 1.0]];
         Shifted : constant Matrix (1 .. 1, 2 .. 2) := [others => [2 => 1.0]];
         Low     : constant Matrix (1 .. 2, 2 .. 2) :=
           [others => [2 => 1.0]];
      begin
         Check (not Is_Symmetric (Wide) and then not Is_Symmetric (Shifted)
                and then not Is_Symmetric (Low),
                "matrices that are not square");
      end;
   end Test_Known;

   procedure Test_Random is
   begin
      for Number in 1 .. 60 loop
         declare
            N       : constant Index := Int (1, 8);
            M       : constant Dimension := Int (0, 7);
            Name    : constant String := "random QP" & Number'Image;
            Model   : Quadratic_Problem (N, M);
            Answer  : Solution (N, M);
            Work    : QP.Workspace (N, M);
            Result  : QP.Solve_Result (N, M);
            Fresh   : QP.Workspace (N, M);
            Again   : QP.Solve_Result (N, M);
            Changed : Index;
         begin
            Set_Planted (Model, Answer, Rank => Int (0, N));
            Expect (Name, Model, Optimal_Verified, Value (Model, Answer.X));

            --  From the answer to another problem with the same rows
            QP.Solve (Model, Work, Result);
            Changed := Int (1, N);
            Model.Linear.Cost (Changed) :=
              Model.Linear.Cost (Changed) + Coeff_Float (Int (-3, 3));
            Model.Linear.Upper (Changed) :=
              Bound_Float'Min
                (Model.Linear.Upper (Changed), Answer.X (Changed) + 1.0);
            QP.Solve_Again (Model, Work, Again);
            QP.Solve (Model, Fresh, Result);
            Check (Again.Status = Result.Status
                   and then abs (Again.Objective - Result.Objective)
                              <= 1.0E-6
                                 * Long_Float'Max
                                     (1.0, abs Result.Objective),
                   Name & ": " & Again.Status'Image & Again.Objective'Image
                   & " again, but " & Result.Status'Image
                   & Result.Objective'Image & " from the beginning");

            Set_Random (Model.Linear);
            Model.Linear.Sense := Minimize;
            Set_Convex (Model.Q, Int (0, N));
            QP.Solve (Model, Work, Result);
            Check
              (Result.Status in Optimal_Verified | Infeasible_Verified
                 | Unbounded_Verified,
               Name & ": " & Result.Status'Image);

            --  Less than convex in one direction
            Model.Q (1, 1) := Model.Q (1, 1) - 200.0;
            QP.Solve (Model, Work, Result);
            Check (Result.Status = Nonconvex_Objective,
                   Name & ", not convex: " & Result.Status'Image);
         end;
      end loop;
   end Test_Random;

   procedure Test_Limits is
      Model  : Quadratic_Problem (7, 5);
      Answer : Solution (7, 5);
      Work   : QP.Workspace (7, 5);
      Result : QP.Solve_Result (7, 5);
      Needed : Natural;
   begin
      for Number in 1 .. 8 loop
         Set_Planted (Model, Answer, Rank => 5);
         QP.Solve (Model, Work, Result);
         Needed := Result.Iterations;
         for Limit in 0 .. Needed loop
            QP.Solve (Model, Work, Result, Max_Iterations => Limit);
            Check (Result.Iterations <= Limit, "more steps than allowed");
            Check
              ((if Limit = Needed then Result.Status = Optimal_Verified
                else Result.Status in Iteration_Limit | Optimal_Verified),
               "a limit of" & Limit'Image & " of" & Needed'Image & ": "
               & Result.Status'Image);
         end loop;

         --  Nothing has changed: the answer is there at once.
         QP.Solve (Model, Work, Result);
         QP.Solve_Again (Model, Work, Result);
         Check (Result.Status = Optimal_Verified
                and then Result.Iterations <= 2,
                "the same problem again:" & Result.Iterations'Image
                & " steps");
      end loop;
   end Test_Limits;

   procedure Run is
   begin
      Seed (5);
      Test_Known;
      Test_Random;
      Test_Limits;
      Report ("qp");
   end Run;

end QP_Tests;
