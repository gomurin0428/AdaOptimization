pragma Ada_2022;

with Optimization.LP;
with Optimization.Sparse;
with Optimization.Types;
with Sample_Problems;
with Test_Support;

--  The simplex method. Its postcondition, which runs in this build, says that
--  the certificate behind each status was accepted; the tests are about
--  getting the right status, and the value where it is known.
package body LP_Tests is
   use Optimization;
   use Optimization.Types;
   use Sample_Problems;
   use Test_Support;

   No_Bound : constant := Infinity_Bound;

   procedure Expect
     (Name      : String;
      Model     : Dense_Problem;
      Status    : Solve_Status;
      Objective : Long_Float := 0.0)
   is
      Work   : LP.Workspace (Model.Num_Vars, Model.Num_Rows);
      Result : LP.Solve_Result (Model.Num_Vars, Model.Num_Rows);
   begin
      LP.Solve (Model, Work, Result);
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

   --  The example of the README
   procedure Test_Example is
      Model  : constant LP.Dense_Problem (Num_Vars => 3, Num_Rows => 2) :=
        (Num_Vars => 3,
         Num_Rows => 2,
         Sense    => Minimize,
         Cost     => [-3.0, -2.0, -4.0],
         Lower    => [0.0, 0.0, 0.0],
         Upper    => [LP.Infinity_Bound, LP.Infinity_Bound,
                      LP.Infinity_Bound],
         A        => [[1.0, 1.0, 2.0],
                      [2.0, 0.0, 3.0]],
         Row_Min  => [-LP.Infinity_Bound, -LP.Infinity_Bound],
         Row_Max  => [8.0, 12.0]);
      Work   : LP.Workspace (Num_Vars => 3, Num_Rows => 2);
      Result : LP.Solve_Result (Num_Vars => 3, Num_Rows => 2);
   begin
      LP.Solve (Model, Work, Result, Max_Iterations => 200);
      Check (Result.Status = Optimal_Verified
             and then abs (Result.Objective + 22.0) <= 1.0E-9
             and then abs (Result.X (1) - 6.0) <= 1.0E-9
             and then abs (Result.X (2) - 2.0) <= 1.0E-9
             and then abs Result.X (3) <= 1.0E-9,
             "the example of the README");
   end Test_Example;

   --  Matrices by their entries
   procedure Test_Sparse is
      --  The matrix of the example above
      Example : constant Sparse_Matrix :=
        (Num_Rows    => 2,
         Num_Cols    => 3,
         Num_Entries => 5,
         Col_End     => [0, 2, 3, 5],
         Row         => [1, 2, 1, 1, 2],
         Value       => [1.0, 2.0, 1.0, 2.0, 3.0]);
      Wrong   : Sparse_Matrix := Example;
      A       : Matrix (1 .. 2, 1 .. 3);
      Empty   : Sparse_Matrix (0, 0, 0);
      Nothing : Matrix (1 .. 0, 1 .. 0);

      --  A matrix with this share of entries, there and back again
      procedure Check_Round_Trip (Rows, Cols : Index; Percent : Natural) is
         From, To : Matrix (1 .. Rows, 1 .. Cols) :=
           [others => [others => 0.0]];
         Last     : Entry_Count := 0;
      begin
         for J in 1 .. Cols loop
            for I in 1 .. Rows loop
               if Chance (Percent) then
                  From (I, J) := Coeff_Float (Int (1, 9));
                  Last := Last + 1;
               end if;
            end loop;
         end loop;
         declare
            S : Sparse_Matrix (Rows, Cols, Last);
            K : Entry_Count := 0;
         begin
            for J in 1 .. Cols loop
               for I in 1 .. Rows loop
                  if From (I, J) /= 0.0 then
                     K := K + 1;
                     S.Row (K) := I;
                     S.Value (K) := From (I, J);
                  end if;
               end loop;
               S.Col_End (J) := K;
            end loop;
            Check (Is_Well_Formed (S), "a sparse matrix that is wrong");
            To := [others => [others => 7.0]];
            Sparse.Unpack (S, To);
            Check (To = From, "a sparse matrix that becomes another one");
         end;
      end Check_Round_Trip;
   begin
      Check (Is_Well_Formed (Example) and then Is_Well_Formed (Empty),
             "a sparse matrix that is right");
      Sparse.Unpack (Example, A);
      Check (A = [[1.0, 1.0, 2.0], [2.0, 0.0, 3.0]],
             "the sparse matrix of the example");
      Sparse.Unpack (Empty, Nothing);

      Wrong.Row (2) := 3;
      Check (not Is_Well_Formed (Wrong), "a row that does not exist");
      Wrong.Row (1 .. 2) := [2, 1];
      Check (not Is_Well_Formed (Wrong), "rows that do not increase");
      Wrong.Row (1 .. 2) := [1, 1];
      Check (not Is_Well_Formed (Wrong), "an entry that is there twice");
      Wrong := Example;
      Wrong.Col_End := [0, 3, 2, 5];
      Check (not Is_Well_Formed (Wrong), "columns that overlap");
      Wrong.Col_End := [0, 2, 3, 4];
      Check (not Is_Well_Formed (Wrong), "an entry without a column");
      Wrong.Col_End := [1, 2, 3, 5];
      Check (not Is_Well_Formed (Wrong), "a first entry without a column");
      declare
         --  Only the order of the columns is wrong here: the rows increase
         --  from entry to entry.
         Back : constant Sparse_Matrix :=
           (Num_Rows    => 5,
            Num_Cols    => 3,
            Num_Entries => 5,
            Col_End     => [0, 3, 2, 5],
            Row         => [1, 2, 3, 4, 5],
            Value       => [others => 1.0]);
      begin
         Check (not Is_Well_Formed (Back), "a column that ends too early");
      end;

      for Number in 1 .. 40 loop
         Check_Round_Trip (Int (1, 8), Int (1, 8), Int (0, 100));
      end loop;
   end Test_Sparse;

   procedure Test_Known is
      Model : Dense_Problem (4, 3);
   begin
      --  E. M. L. Beale, 1955: the textbook rule for the pivots goes round in
      --  a circle here.
      Model.Cost := [-0.75, 150.0, -0.02, 6.0];
      Model.A := [[0.25, -60.0, -0.04, 9.0],
                  [0.5, -90.0, -0.02, 3.0],
                  [0.0, 0.0, 1.0, 0.0]];
      Model.Row_Max := [0.0, 0.0, 1.0];
      Expect ("Beale", Model, Optimal_Verified, -0.05);

      --  Bounds that leave a single point, and rows that repeat each other
      Model.Lower := [1.0, 2.0, 3.0, 4.0];
      Model.Upper := [1.0, 2.0, 3.0, 4.0];
      Model.A := [others => [1.0, 1.0, 1.0, 1.0]];
      Model.Row_Min := [10.0, 10.0, 10.0];
      Model.Row_Max := [10.0, 10.0, 10.0];
      Model.Cost := [1.0, 1.0, 1.0, 1.0];
      Expect ("a single point", Model, Optimal_Verified, 10.0);
      Model.Row_Min (3) := 11.0;
      Model.Row_Max (3) := 11.0;
      Expect ("a single point too few", Model, Infeasible_Verified);

      --  Free variables
      Model.Lower := [others => -No_Bound];
      Model.Upper := [others => No_Bound];
      Model.A := [[1.0, 1.0, 0.0, 0.0], [1.0, -1.0, 0.0, 0.0],
                  [0.0, 0.0, 1.0, 1.0]];
      Model.Row_Min := [4.0, 2.0, 1.0];
      Model.Row_Max := [4.0, 2.0, 1.0];
      Model.Cost := [1.0, 2.0, 3.0, 3.0];
      Expect ("free variables", Model, Optimal_Verified, 8.0);
      Model.Cost (4) := 2.0;
      Expect ("free variables, unbounded", Model, Unbounded_Verified);
      Model.Cost (4) := 3.0;
      Model.Sense := Maximize;
      Expect ("free variables, maximized", Model, Optimal_Verified, 8.0);
   end Test_Known;

   --  V. Klee and G. J. Minty, 1972: a cube that some rules visit every
   --  corner of
   procedure Test_Klee_Minty is
      N     : constant := 9;
      Model : Dense_Problem (N, N);
   begin
      Model.Sense := Maximize;
      for I in 1 .. N loop
         Model.Cost (I) := 2.0 ** (N - I);
         for J in 1 .. I - 1 loop
            Model.A (I, J) := 2.0 ** (I - J + 1);
         end loop;
         Model.A (I, I) := 1.0;
         Model.Row_Max (I) := 5.0 ** I;
      end loop;
      Expect ("Klee-Minty", Model, Optimal_Verified, 5.0 ** N);
   end Test_Klee_Minty;

   --  Each condition of Is_Valid, broken by itself in the first and in the
   --  last variable or row
   procedure Test_Validity is
      procedure Expect_Invalid (Name : String; Model : Dense_Problem) is
      begin
         Check (not Is_Valid (Model), Name);
         Expect (Name, Model, Invalid_Model);
      end Expect_Invalid;

      Right : Dense_Problem (3, 3);  --  the problem that is only declared
   begin
      Expect ("nothing to do", Right, Optimal_Verified, 0.0);
      for K in 1 .. 3 loop
         if K /= 2 then
            for Is_Row in Boolean loop
               declare
                  procedure Set (Name : String; Least, Most : Bound_Float) is
                     Model : Dense_Problem := Right;
                  begin
                     if Is_Row then
                        Model.Row_Min (K) := Least;
                        Model.Row_Max (K) := Most;
                     else
                        Model.Lower (K) := Least;
                        Model.Upper (K) := Most;
                     end if;
                     Expect_Invalid
                       ((if Is_Row then "a row" else "a variable")
                        & K'Image & " with " & Name, Model);
                  end Set;
               begin
                  Set ("bounds that contradict each other", 2.0, 1.0);
                  Set ("a lower bound that is infinite", No_Bound, No_Bound);
                  Set ("an upper bound that is infinite", -No_Bound,
                       -No_Bound);
               end;
            end loop;
         end if;
      end loop;
   end Test_Validity;

   procedure Test_Shapes is
      One  : Dense_Problem (1, 0);
      Many : Dense_Problem (1, 40);
   begin
      One.Cost := [1.0];
      Expect ("no rows", One, Optimal_Verified, 0.0);
      One.Cost := [-1.0];
      Expect ("no rows, unbounded", One, Unbounded_Verified);
      One.Upper := [7.0];
      Expect ("no rows, bounded", One, Optimal_Verified, -7.0);

      for I in 1 .. 40 loop
         Many.A (I, 1) := Coeff_Float (I);
         Many.Row_Max (I) := 100.0;
      end loop;
      Many.Sense := Maximize;
      Many.Cost := [2.0];
      Expect ("many rows", Many, Optimal_Verified, 5.0);
      Many.Row_Min (1) := 5.0;
      Expect ("many rows, too much", Many, Infeasible_Verified);
   end Test_Shapes;

   procedure Test_Limits is
      Model  : Dense_Problem (8, 6);
      Answer : Solution (8, 6);
      Work   : LP.Workspace (8, 6);
      Result : LP.Solve_Result (8, 6);
      Needed : Natural;
   begin
      for Number in 1 .. 20 loop
         Set_Planted (Model, Answer);
         LP.Solve (Model, Work, Result);
         Needed := Result.Iterations;
         for Limit in 0 .. Needed loop
            LP.Solve (Model, Work, Result, Max_Iterations => Limit);
            Check (Result.Iterations <= Limit, "more pivots than allowed");
            Check
              ((if Limit = Needed then Result.Status = Optimal_Verified
                else Result.Status = Iteration_Limit),
               "a limit of" & Limit'Image & " of" & Needed'Image & ": "
               & Result.Status'Image);
         end loop;

         --  From the answer to a problem that differs a little
         LP.Solve (Model, Work, Result);
         Model.Cost (Int (1, 8)) := Model.Cost (Int (1, 8)) + 1.0;
         LP.Solve_Again (Model, Work, Result);
         Expect ("solved again", Model, Result.Status, Result.Objective);
      end loop;

      --  Without a call before
      declare
         New_Work : LP.Workspace (8, 6);
      begin
         LP.Solve_Again (Model, New_Work, Result);
         Expect ("solved again without a first time", Model, Result.Status,
                 Result.Objective);
      end;
   end Test_Limits;

   procedure Test_Random is
   begin
      for Number in 1 .. 100 loop
         declare
            N      : constant Index := Int (1, 9);
            M      : constant Dimension := Int (0, 9);
            Rows   : constant Index := Index'Max (M, 1);
            Name   : constant String := "random LP" & Number'Image;
            Model  : Dense_Problem (N, M);
            Answer : Solution (N, M);
            Work   : LP.Workspace (N, M);
            Result : LP.Solve_Result (N, M);
            Worse  : Dense_Problem (N, Rows);
            Reason : Solution (N, Rows);
         begin
            Set_Planted (Model, Answer);
            Answer.Objective := 0.0;
            for J in 1 .. N loop
               Answer.Objective :=
                 Answer.Objective + Model.Cost (J) * Answer.X (J);
            end loop;
            Expect (Name, Model, Optimal_Verified, Answer.Objective);

            --  The best point is the only one, and so are the multipliers
            --  unless too many rows meet there.
            LP.Solve (Model, Work, Result);
            Check
              ((for all I in 1 .. M =>
                  (if Answer.Row_Dual (I) = 0.0
                   then abs Result.Row_Dual (I) <= 1.0E-6)),
               Name & ": a price for a row that is not at a bound");

            Set_Unbounded (Model, Answer);
            Expect (Name & ", unbounded", Model, Unbounded_Verified);
            Set_Infeasible (Worse, Reason);
            Expect (Name & ", infeasible", Worse, Infeasible_Verified);

            Set_Random (Model);
            LP.Solve (Model, Work, Result);
            Check
              (Result.Status in Optimal_Verified | Infeasible_Verified
                 | Unbounded_Verified,
               Name & ": " & Result.Status'Image);
         end;
      end loop;
   end Test_Random;

   procedure Run is
   begin
      Seed (2);
      Test_Example;
      Test_Sparse;
      Test_Known;
      Test_Klee_Minty;
      Test_Validity;
      Test_Shapes;
      Test_Limits;
      Test_Random;
      Report ("lp");
   end Run;

end LP_Tests;
