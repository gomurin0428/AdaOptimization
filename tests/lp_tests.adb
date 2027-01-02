pragma Ada_2022;

with Optimization.Basis_Tests;
with Optimization.LP;
with Optimization.Simplex_Tests;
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

   --  Of all random problems: the pivots, and how many were left without an
   --  answer (Numerical_Difficulties), which only hard and large ones may be
   Pivots         : Natural := 0;
   Unsolved       : Natural := 0;
   Unsolved_Again : Natural := 0;
   Unsolved_Near  : Natural := 0;

   --  How often a limit ended a part, and how often there was a feasible point
   --  then
   Stops  : Natural := 0;
   Points : Natural := 0;

   --  Tolerances not far from the size of rounding errors, and how many hard
   --  problems were left without an answer that is as exact as that
   Fine          : constant Tolerances :=
     (Primal => 1.0E-11, Rounding => 1.0E-13, Gap => 1.0E-11);
   Unsolved_Fine : Natural := 0;

   procedure Expect
     (Name      : String;
      Model     : Dense_Problem;
      Status    : Solve_Status;
      Objective : Long_Float := 0.0;
      Is_Hard   : Boolean := False;
      Tolerance : Tolerances := Default_Tolerances)
   is
      Work   : LP.Workspace (Model.Num_Vars, Model.Num_Rows);
      Result : LP.Solve_Result (Model.Num_Vars, Model.Num_Rows);
   begin
      Fill (Result);
      LP.Solve (Model, Work, Result, Tolerance => Tolerance);
      Pivots := Pivots + Result.Iterations;
      Check (Is_Clear (Model.Sense, Result),
             Name & ": something that means nothing is not zero");
      if Is_Hard
        and then Result.Status in Iteration_Limit | Numerical_Difficulties
      then
         if Tolerance = Fine then
            Unsolved_Fine := Unsolved_Fine + 1;
         else
            Unsolved := Unsolved + 1;
         end if;
         return;
      end if;
      Check (Result.Status = Status,
             Name & ": " & Result.Status'Image & ", not " & Status'Image);
      if Status = Optimal_Verified then
         Check
           (abs (Result.Objective - Objective)
              <= Tolerance.Gap * Long_Float'Max (1.0, abs Objective),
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
      for Number in Circle loop
         declare
            Round : Dense_Problem (5, 4);
            Best  : Long_Float;
         begin
            Set_Circle (Round, Number, Best);
            Expect ("circle" & Number'Image, Round, Optimal_Verified, Best);
         end;
      end loop;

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

   --  Data of very different sizes, where the rounding error of one number is
   --  as large as another number
   procedure Test_Sizes is
      Small : Dense_Problem (2, 2);
      Point : Dense_Problem (2, 3);
      Loops : Dense_Problem (2, 5);
      Parts : Dense_Problem (3, 4);
      Level : Dense_Problem (5, 2);
      Large : Dense_Problem (1, 1);
   begin
      Expect ("a single bound far away", One_Far_Bound, Optimal_Verified,
              0.0);
      Expect ("no end, and a bound far away", No_End, Unbounded_Verified);

      --  The best value is larger than any bound can be, or smaller.
      Large.Cost := [1.0];
      Large.Lower := [-No_Bound];
      Large.A := [[1.0E-5]];
      Large.Row_Min := [1.0E16];
      Expect ("a value beyond all bounds", Large, Optimal_Verified, 1.0E21);
      Large.A := [[-1.0E-5]];
      Large.Sense := Maximize;
      Expect ("a value below all bounds", Large, Optimal_Verified, -1.0E21);

      --  Costs that are worth 20000 and 0.8
      Small.Sense := Maximize;
      Small.Cost := [200.0, 8.0E-8];
      Small.A := [[40.0, 0.0], [0.0, 0.5]];
      Small.Row_Max := [4000.0, 5.0E6];
      Expect ("a small cost", Small, Optimal_Verified, 20_000.8);

      --  The only point is (0, 3.0E7).
      Point.Cost := [2.0, 9.0];
      Point.A := [[1.0, 20.0], [-30.0, 0.0], [-90.0, -70.0]];
      Point.Row_Min := [-No_Bound, 0.0, -2.1E9];
      Point.Row_Max := [6.0E8, No_Bound, -2.1E9];
      Expect ("a single point far away", Point, Optimal_Verified, 2.7E8);

      --  The only point is (8.0E7, 5). Rounding makes it look feasible from
      --  one basis and infeasible from the next, and back again.
      Loops.Cost := [8.0, 9.0];
      Loops.A := [[700.0, -6.0], [9000.0, 1000.0], [0.0, -100.0],
                  [0.0, -4.0], [0.0, 100.0]];
      Loops.Row_Min := [55_999_999_970.0, 720_000_005_000.0, -500.0, -20.0,
                        500.0];
      Loops.Row_Max := [55_999_999_970.0, No_Bound, No_Bound, No_Bound,
                        500.0];
      Expect ("a point that seems to come and go", Loops, Optimal_Verified,
              640_000_045.0);

      --  Three parts that add up to one only within the tolerance
      Parts.Cost := [1.0, 2.0, 3.0];
      Parts.A := [[1.0, 1.0, 1.0], [1.0, 0.0, 0.0], [0.0, 1.0, 0.0],
                  [0.0, 0.0, 1.0]];
      Parts.Row_Min := [1.0, 0.33333333, 0.33333333, 0.33333333];
      Parts.Row_Max := Parts.Row_Min;
      Expect ("rounded thirds", Parts, Optimal_Verified, 2.0);
      Parts.Row_Min (4) := 0.33333;
      Parts.Row_Max (4) := 0.33333;
      Expect ("thirds with too few digits", Parts, Infeasible_Verified);

      --  The costs are 8.0E9 times one equation plus 7000 times the other,
      --  and so the objective is the same everywhere.
      Level.A := [[1.0, -70.0, -5000.0, -40.0, 1.0],
                  [0.0, 9000.0, -9.0, 0.0, -600.0]];
      for J in 1 .. 5 loop
         Level.Cost (J) := 8.0E9 * Level.A (1, J) + 7000.0 * Level.A (2, J);
      end loop;
      Level.Row_Min := [-25_080.0, -45.0];
      Level.Row_Max := Level.Row_Min;
      Expect ("a level objective", Level, Optimal_Verified,
              -200_640_000_315_000.0);
   end Test_Sizes;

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
         Work   : LP.Workspace (Model.Num_Vars, Model.Num_Rows);
         Result : LP.Solve_Result (Model.Num_Vars, Model.Num_Rows);
      begin
         Check (not Is_Valid (Model), Name);
         Expect (Name, Model, Invalid_Model);
         LP.Solve_Again (Model, Work, Result);
         Check (Result.Status = Invalid_Model, Name & ", solved again");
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

   ---------------------
   -- Random problems --
   ---------------------

   --  Numbers of very different sizes. The answer is known, but rounding
   --  errors can hide it.
   procedure Try_Hard (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (8, Number));
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Hard (Model, Answer);
         if Chance (50) then
            Change_Units (Model);
         end if;
         Expect ("hard LP" & Number'Image, Model, Optimal_Verified,
                 Answer.Objective, Is_Hard => True);
      end;
   end Try_Hard;

   --  Nothing is known but that there is an answer.
   procedure Try_Any (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (8, Number));
         Model  : Dense_Problem (N, M);
         Work   : LP.Workspace (N, M);
         Result : LP.Solve_Result (N, M);
      begin
         Set_Random (Model);
         Change_Units (Model);
         LP.Solve (Model, Work, Result);
         Pivots := Pivots + Result.Iterations;
         if N > 9 and then Result.Status = Numerical_Difficulties then
            Unsolved := Unsolved + 1;
         else
            Check
              (Result.Status in Optimal_Verified | Infeasible_Verified
                 | Unbounded_Verified,
               "LP" & Number'Image & ": " & Result.Status'Image);
         end if;
      end;
   end Try_Any;

   --  Small whole numbers, and one problem for each answer
   procedure Try_Small (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (9, Number));
         Rows   : constant Index := Index'Max (M, 1);
         Name   : constant String := "small LP" & Number'Image;
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
         Work   : LP.Workspace (N, M);
         Result : LP.Solve_Result (N, M);
         Worse  : Dense_Problem (N, Rows);
         Reason : Solution (N, Rows);
      begin
         Set_Planted (Model, Answer);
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
      end;
   end Try_Small;

   --  A far bound must not keep an answer from being proved.
   procedure Try_Far (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Index := Int (1, Most (8, Number));
         Name   : constant String := "LP" & Number'Image & ", far bounds";
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
         Part   : Dense_Problem (N, M);
      begin
         Set_Planted (Model, Answer);
         Turn_Around (Model);
         if not Runs_Away (Model) then
            Set_Far_Bounds (Model);
            Expect (Name, Model, Optimal_Verified, Answer.Objective);
            Expect (Name & ", exactly", Model, Optimal_Verified,
                    Answer.Objective, Is_Hard => True, Tolerance => Fine);
         end if;
         Set_Infeasible (Model, Answer);
         Turn_Around (Model);

         Part := Model;
         Keep_Needed (Part, Answer.Farkas);
         if not Runs_Away (Part, Is_Empty => True) then
            Set_Far_Bounds (Model);
            Expect (Name & ", infeasible", Model, Infeasible_Verified);
         end if;
      end;
   end Try_Far;

   --  With as many pivots as the answer needs, and with fewer
   procedure Try_Limit (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 8);
         M      : constant Dimension := Int (0, 6);
         Name   : constant String := "limited LP" & Number'Image;
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
         Work   : LP.Workspace (N, M);
         Result : LP.Solve_Result (N, M);
         Needed : Natural;
         Limit  : Natural;
         Other  : Dense_Problem (N, M);
         Memory : LP.Workspace (N, M);
         Again  : LP.Solve_Result (N, M);
      begin
         Set_Planted (Model, Answer);
         LP.Solve (Model, Work, Result);
         LP.Solve_Again (Model, Memory, Again);
         Check (Again = Result, Name & ": Solve_Again with a new workspace");
         if Chance (50) then
            Set_Random (Other);
         else
            --  This leaves the largest and the smallest numbers behind.
            Set_Extreme (Other);
         end if;
         LP.Solve (Other, Memory, Again);
         LP.Solve (Model, Memory, Again);
         Check (Again = Result, Name & ": Solve after another problem");
         LP.Solve (Other, Memory, Again, Max_Iterations => Int (0, 3));
         LP.Solve (Model, Memory, Again);
         Check (Again = Result, Name & ": Solve after another one stopped");
         Needed := Result.Iterations;
         LP.Solve (Model, Work, Result, Max_Iterations => Needed);
         Check (Result.Status = Optimal_Verified,
                Name & ": " & Result.Status'Image & " after all pivots");
         if Needed > 0 then
            Limit := Int (0, Needed - 1);
            LP.Solve (Model, Work, Result, Max_Iterations => Limit);
            Check (LP.Is_Stopped (Work) and then Result.Iterations = Limit
                   and then Is_Clear (Model.Sense, Result),
                   Name & ": " & Result.Status'Image & " after"
                   & Result.Iterations'Image & " pivots, not" & Limit'Image);
         end if;
      end;
   end Try_Limit;

   --  Solved in parts of any size, a problem takes the same pivots and has the
   --  same answer, to the last bit.
   procedure Try_Parts (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (8, Number));
         Name   : constant String := "LP" & Number'Image & " in parts";
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
         Work   : LP.Workspace (N, M);
         Whole  : LP.Solve_Result (N, M);
         Memory : LP.Workspace (N, M);
         Part   : LP.Solve_Result (N, M);
         Size   : constant Positive := Int (1, 6);
         Sum    : Natural := 0;
         Best   : Long_Float := 1.0E200;
         Value  : Long_Float;
      begin
         if Chance (50) then
            Set_Hard (Model, Answer);
         else
            Set_Random (Model);
         end if;
         if Chance (50) then
            Change_Units (Model);
         end if;
         if Chance (50) then
            Turn_Around (Model);
         end if;
         LP.Solve (Model, Work, Whole);
         Check (not LP.Is_Stopped (Memory),
                Name & ": stopped with a new workspace");
         LP.Continue (Model, Memory, Part);
         Check (Part = Whole, Name & ": Continue with a new workspace");
         Fill (Part);
         LP.Solve (Model, Memory, Part, Max_Iterations => Int (0, Size));
         while LP.Is_Stopped (Memory) loop
            Stops := Stops + 1;
            Sum := Sum + Part.Iterations;
            Check (Is_Clear (Model.Sense, Part),
                   Name & ": something that means nothing is not zero");
            if Part.Status = Feasible_Suboptimal then
               --  The primal method improves one feasible point after another,
               --  but for what the tolerances allow.
               Points := Points + 1;
               Value :=
                 (if Model.Sense = Minimize then Part.Objective
                  else -Part.Objective);
               Check (Value <= Best + 1.0E-5 * Long_Float'Max (1.0, abs Best),
                      Name & ": a worse point," & Value'Image & " after"
                      & Best'Image);
               Best := Value;
            end if;
            LP.Continue
              (Model, Memory, Part, Max_Iterations => Int (0, Size));
         end loop;
         Part.Iterations := Part.Iterations + Sum;
         Check (Part = Whole,
                Name & ": " & Part.Status'Image & " after"
                & Part.Iterations'Image & " pivots, not "
                & Whole.Status'Image & " after" & Whole.Iterations'Image);

         --  Nothing to go on with: as if the problem came again
         LP.Continue (Model, Memory, Part);
         LP.Solve_Again (Model, Work, Whole);
         Check (Part = Whole, Name & ": Continue after the end");
      end;
   end Try_Parts;

   procedure Try_Fine (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 8);
         M      : constant Dimension := Int (0, 6);
         Name   : constant String := "LP" & Number'Image & ", exactly";
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Planted (Model, Answer);
         Expect (Name, Model, Optimal_Verified, Answer.Objective,
                 Tolerance => Fine);
         Set_Hard (Model, Answer);
         Expect ("hard " & Name, Model, Optimal_Verified, Answer.Objective,
                 Is_Hard => True, Tolerance => Fine);
      end;
   end Try_Fine;

   --  One workspace for problems that differ a little from the one before
   procedure Try_Rounds
     (Name : String; N : Index; M : Dimension; Rounds : Positive)
   is
      Model  : Dense_Problem (N, M);
      Answer : Solution (N, M);
      Work   : LP.Workspace (N, M);
      Result : LP.Solve_Result (N, M);
      J, I   : Index;
   begin
      Set_Planted (Model, Answer);
      LP.Solve (Model, Work, Result);
      for Round in 1 .. Rounds loop
         J := Int (1, N);
         Model.Cost (J) := Coeff_Float (Int (-9, 9));
         Model.Lower (J) := Coeff_Float (Int (-9, 0));
         Model.Upper (J) := Coeff_Float (Int (1, 9));
         if M > 0 then
            I := Int (1, M);
            Model.Row_Min (I) := Coeff_Float (Int (-40, 0));
            Model.Row_Max (I) := Coeff_Float (Int (1, 40));
         end if;
         LP.Solve_Again (Model, Work, Result);
         Pivots := Pivots + Result.Iterations;
         Check (Result.Status in Optimal_Verified | Infeasible_Verified
                  | Unbounded_Verified,
                Name & ", round" & Round'Image & ": " & Result.Status'Image);
         Expect (Name & ", round" & Round'Image, Model, Result.Status,
                 Result.Objective);
      end loop;
   end Try_Rounds;

   procedure Try_Again (Number : Positive) is
   begin
      Seed (Number);
      Try_Rounds ("LP" & Number'Image, N => Int (1, 7), M => Int (0, 6),
                  Rounds => 3);
   end Try_Again;

   --  The same with changes of other kinds, and in units of their own. What
   --  Solve_Again cannot answer then, Solve could not either, but for a few.
   procedure Try_Changes (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (8, Number));
         Model  : Dense_Problem (N, M);
         Work   : LP.Workspace (N, M);
         Result : LP.Solve_Result (N, M);
      begin
         Set_Random (Model);
         Change_Units (Model);
         LP.Solve (Model, Work, Result);
         for Round in 1 .. 4 loop
            Change (Model);
            LP.Solve_Again (Model, Work, Result);
            Pivots := Pivots + Result.Iterations;
            if Result.Status = Numerical_Difficulties then
               Unsolved_Again := Unsolved_Again + 1;
            end if;
         end loop;
      end;
   end Try_Changes;

   --  Hardly a point, or none by a little. What is missing then can be too
   --  much for the tolerances, and too little for the proof that there is no
   --  point.
   procedure Try_Near (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 9);
         M      : constant Index := Int (2, 8);
         Name   : constant String := "LP" & Number'Image & ", hardly a point";
         Sign   : constant Integer := Int (-1, 1);
         Slack  : constant Long_Float :=
           Long_Float (Sign) * 10.0 ** Int (-9, -5);
         Model  : Dense_Problem (N, M);
         Work   : LP.Workspace (N, M);
         Result : LP.Solve_Result (N, M);

         procedure Solve (Name : String) is
         begin
            LP.Solve (Model, Work, Result);
            Pivots := Pivots + Result.Iterations;
            if Result.Status = Numerical_Difficulties then
               Unsolved_Near := Unsolved_Near + 1;
               Check (Slack < 0.0, Name & ": no answer");
            end if;
         end Solve;
      begin
         Set_Nearly_Infeasible (Model, Slack);
         Solve (Name);
         if Result.Status = Optimal_Verified and then not Runs_Away (Model)
         then
            Set_Far_Bounds (Model);
            Solve (Name & ", far bounds");
         end if;
      end;
   end Try_Near;

   --  Too hard for most answers: this is about the numbers on the way, none
   --  of which may overflow. The status passes the check that it has passed
   --  in the solver.
   procedure Try_Extreme (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 12);
         M      : constant Index := Int (1, 12);
         Model  : Dense_Problem (N, M);
         Work   : LP.Workspace (N, M);
         Result : LP.Solve_Result (N, M);
      begin
         Set_Extreme (Model);
         LP.Solve (Model, Work, Result);
         Check (LP.Is_Proved (Model, Result, Default_Tolerances),
                "extreme LP" & Number'Image & ": " & Result.Status'Image);
         Model.Cost (1) := Model.Cost (N);
         Model.Lower (1) := -No_Bound;
         LP.Solve_Again (Model, Work, Result);
         Check (LP.Is_Proved (Model, Result, Default_Tolerances),
                "extreme LP" & Number'Image & ", again: "
                & Result.Status'Image);
      end;
   end Try_Extreme;

   procedure Try (Number : Positive) is
   begin
      Try_Hard (Number);
      Try_Any (Number);
      Try_Small (Number);
      Try_Far (Number);
      Try_Limit (Number);
      Try_Parts (Number);
      Try_Fine (Number);
      Try_Again (Number);
      Try_Changes (Number);
      Try_Near (Number);
      Try_Extreme (Number);
   end Try;

   procedure Run is
   begin
      Basis_Tests.Run;
      Simplex_Tests.Run;
      Seed (2);
      Test_Example;
      Test_Sparse;
      Test_Known;
      Test_Sizes;
      Test_Klee_Minty;
      Test_Validity;
      Test_Shapes;
      if Checks_Contracts then
         for Number in 1 .. 5 loop
            Try (Number);
         end loop;
      else
         --  More pivots with one tableau than until it is computed again
         Try_Rounds ("many rounds", N => 5, M => 4, Rounds => 200);
         for Number in 1 .. 20_000 loop
            Try (Number);
         end loop;
         Check (Stops >= 49_000 and then Points >= 15_000,
                "parts with a limit:" & Stops'Image & ", with a point:"
                & Points'Image);
         Check (Pivots <= 1_125_000,
                "a slower method:" & Pivots'Image & " pivots");
         Check (Unsolved <= 5 and then Unsolved_Fine <= 220
                and then Unsolved_Again <= 240 and then Unsolved_Near <= 530,
                "problems without an answer:" & Unsolved'Image
                & Unsolved_Fine'Image & Unsolved_Again'Image
                & Unsolved_Near'Image);
      end if;
      Report ("lp");
   end Run;

end LP_Tests;
