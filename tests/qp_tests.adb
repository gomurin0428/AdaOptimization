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

   --  Of all random problems: the steps, and how many were left without an
   --  answer (Numerical_Difficulties), which only hard and large ones may be
   Steps          : Natural := 0;
   Unsolved       : Natural := 0;
   Unsolved_Flat  : Natural := 0;
   Unsolved_Again : Natural := 0;

   --  The same for the problems of Try_Steps
   Steps_In_Steps : Natural := 0;

   --  Tolerances not far from the size of rounding errors, and how many hard
   --  problems were left without an answer that is as exact as that
   Fine          : constant Tolerances :=
     (Primal => 1.0E-11, Rounding => 1.0E-13, Gap => 1.0E-11);
   Unsolved_Fine : Natural := 0;

   --  How often a limit ended a part, how often there was a feasible point
   --  then, and in how many problems one was worse than the one before, since
   --  rounding errors had made the method start again
   Stops  : Natural := 0;
   Points : Natural := 0;
   Worse  : Natural := 0;

   procedure Expect
     (Name      : String;
      Model     : Quadratic_Problem;
      Status    : Solve_Status;
      Objective : Long_Float := 0.0;
      Is_Hard   : Boolean := False;
      Tolerance : Tolerances := Default_Tolerances)
   is
      Work   : QP.Workspace (Model.Num_Vars, Model.Num_Rows);
      Result : QP.Solve_Result (Model.Num_Vars, Model.Num_Rows);
   begin
      Fill (Result);
      QP.Solve (Model, Work, Result, Tolerance => Tolerance);
      Steps := Steps + Result.Iterations;
      Check (Is_Clear (Model.Linear.Sense, Result),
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
      if Status = Invalid_Model then
         Fill (Result);
         QP.Solve_Again (Model, Work, Result);
         Check (Result.Status = Invalid_Model
                and then Is_Clear (Model.Linear.Sense, Result),
                Name & ", solved again");
      elsif Status = Optimal_Verified then
         Check
           (abs (Result.Objective - Objective)
              <= Tolerance.Gap * Long_Float'Max (1.0, abs Objective),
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

      --  The circle of a linear program, next to a variable with curvature
      for Number in Circle loop
         declare
            Round : Quadratic_Problem (6, 4);
            Best  : Long_Float;
         begin
            Set_Circle (Round.Linear, Number, Best);
            Round.Q (6, 6) := 1.0;
            Expect ("circle" & Number'Image, Round, Optimal_Verified, Best);
         end;
      end loop;

      --  (X (1) - X (2)) ** 2 is flat along (1, 1).
      Model.Q := [[2.0, -2.0], [-2.0, 2.0]];
      Model.Linear.Cost := [-1.0, -1.0];
      Model.Linear.Row_Min := [-No_Bound];
      Model.Linear.Row_Max := [No_Bound];
      Expect ("down a valley", Model, Unbounded_Verified);
      Model.Linear.Row_Max := [6.0];
      Expect ("down a valley to a row", Model, Optimal_Verified, -6.0);

      --  The same along (1, 1) again, up to a bound that is far away
      Model.Q := [[9.0, -9.0], [-9.0, 9.0]];
      Model.Linear.Cost := [2.0, -2.0];
      Model.Linear.Lower := [-1.0, -No_Bound];
      Model.Linear.Upper := [1.0, 1.0E7];
      Model.Linear.Row_Max := [No_Bound];
      Expect ("a level valley", Model, Optimal_Verified, -2.0 / 9.0);
      Model.Linear.Lower := [-No_Bound, -1.0];
      Model.Linear.Upper := [No_Bound, 1.0E7];
      Model.Q := [[9.0, 9.0], [9.0, 9.0]];
      Model.Linear.Cost := [-1.0, -1.0];
      Expect ("another level valley", Model, Optimal_Verified, -1.0 / 18.0);
      declare
         Far     : Quadratic_Problem (2, 2);
         Endless : Quadratic_Problem (3, 1);
      begin
         Far.Linear := One_Far_Bound;
         Expect ("a single bound far away", Far, Optimal_Verified, 0.0);
         Endless.Linear := No_End;
         Expect ("no end, and a bound far away", Endless, Unbounded_Verified);
      end;

      --  Two of the three factors of Q are almost parallel. What curvature
      --  there seems to be along the flat way is a rounding error.
      declare
         Factors  : constant Matrix (1 .. 3, 1 .. 2) :=
           [[3.0, 2.0], [3.0, 2.0 + 2.0 ** (-8)], [0.0, 1.0]];
         Parallel : Quadratic_Problem (3, 0);
         Twice    : Quadratic_Problem (6, 3);
      begin
         for I in 1 .. 3 loop
            for J in 1 .. 3 loop
               Parallel.Q (I, J) := Factors (I, 1) * Factors (J, 1)
                 + Factors (I, 2) * Factors (J, 2);
            end loop;
         end loop;
         Parallel.Linear.Lower := [others => -No_Bound];
         Parallel.Linear.Cost := [1.0, 2.0, 1.0];
         Expect ("almost parallel", Parallel, Unbounded_Verified);

         --  Each variable twice, and a row that keeps both of them equal
         for I in 1 .. 6 loop
            for J in 1 .. 6 loop
               Twice.Q (I, J) :=
                 Parallel.Q ((I - 1) mod 3 + 1, (J - 1) mod 3 + 1);
            end loop;
         end loop;
         Twice.Linear.Lower := [others => -No_Bound];
         Twice.Linear.Cost (1 .. 3) := Parallel.Linear.Cost;
         for I in 1 .. 3 loop
            Twice.Linear.A (I, I) := -1.0;
            Twice.Linear.A (I, I + 3) := 1.0;
         end loop;
         Twice.Linear.Row_Min := [0.0, 0.0, 0.0];
         Twice.Linear.Row_Max := [0.0, 0.0, 0.0];
         Expect ("almost parallel, twice", Twice, Unbounded_Verified);
      end;

      --  Flat along (9, 5, 1), the only way that the rows leave. The solver
      --  does not see a curvature of quite zero there, because it has to round
      --  5 / 9 and 1 / 9.
      declare
         Tied : Quadratic_Problem (3, 2);
      begin
         Tied.Q :=
           [[303.0, -540.0, -27.0],
            [-540.0, 975.0, -15.0],
            [-27.0, -15.0, 318.0]];
         Tied.Linear.Cost := [-2.0, -6.0, 7.0];
         Tied.Linear.A := [[5.0, -9.0, 0.0], [0.0, 1.0, -5.0]];
         Tied.Linear.Row_Min := [0.0, 0.0];
         Tied.Linear.Row_Max := [0.0, 0.0];
         Expect ("flat along the rows", Tied, Unbounded_Verified);
      end;

      --  The scales can only make so much of the curvature of X (2): next to
      --  that of X (1) it looks like a rounding error, which it is not. The
      --  best point is (1, 1.0E18).
      declare
         Tiny : Quadratic_Problem (2, 0);
      begin
         Tiny.Q := [[1.0, 0.0], [0.0, 1.0E-36]];
         Tiny.Linear.Cost := [-1.0, -1.0E-18];
         Expect ("a tiny curvature", Tiny, Optimal_Verified, -1.0);
      end;

      --  Not convex, although each variable by itself is
      Model.Linear.Lower := [0.0, 0.0];
      Model.Linear.Upper := [No_Bound, No_Bound];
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

   --  A row that many variables move together, each of them by less than a
   --  pivot needs. From seven variables on, this is too hard, which the
   --  solver has to notice after a few steps.
   procedure Test_Small_Pivots is
      Target : constant := 1.0E9;
   begin
      for N in 2 .. 16 loop
         declare
            Model  : Quadratic_Problem (N, 1);
            Work   : QP.Workspace (N, 1);
            Result : QP.Solve_Result (N, 1);
         begin
            for J in 1 .. N - 1 loop
               Model.Q (J, J) := 1.0;
               Model.Linear.Cost (J) := -Target;
               Model.Linear.Lower (J) := -No_Bound;
               Model.Linear.A (1, J) := 1.0E-10;
            end loop;
            --  This one only keeps the others from being scaled.
            Model.Q (N, N) := 1.0;
            Model.Linear.Cost (N) := 1.0;
            Model.Linear.A (1, N) := 1.0E10;
            Model.Linear.Row_Max := [0.5];
            QP.Solve (Model, Work, Result);
            Check
              ((if N < 7
                then Result.Status = Optimal_Verified
                  and then Result.X (1) = Target and then Result.X (N) = 0.0
                else Result.Status in Optimal_Verified
                       | Numerical_Difficulties)
               and then Result.Iterations <= 50,
               "small pivots with" & N'Image & " variables: "
               & Result.Status'Image & " after" & Result.Iterations'Image
               & " steps");
         end;
      end loop;
   end Test_Small_Pivots;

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
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Hard (Model, Answer);
         if Chance (50) then
            Change_Units (Model);
         end if;
         Expect ("hard QP" & Number'Image, Model, Optimal_Verified,
                 Answer.Objective, Is_Hard => True);
      end;
   end Try_Hard;

   --  Nothing is known but that there is an answer. Without a linear cost,
   --  the best point is often the origin, where every slope is zero.
   procedure Try_Any (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (8, Number));
         Model  : Quadratic_Problem (N, M);
         Work   : QP.Workspace (N, M);
         Result : QP.Solve_Result (N, M);
      begin
         Set_Random (Model.Linear);
         Model.Linear.Sense := Minimize;
         Set_Convex (Model.Q, Int (0, N));
         Change_Units (Model);
         if Chance (25) then
            Model.Linear.Cost := [others => 0.0];
         end if;
         QP.Solve (Model, Work, Result);
         Steps := Steps + Result.Iterations;
         if N > 9 and then Result.Status = Numerical_Difficulties then
            Unsolved := Unsolved + 1;
         else
            Check
              (Result.Status in Optimal_Verified | Infeasible_Verified
                 | Unbounded_Verified,
               "QP" & Number'Image & ": " & Result.Status'Image);
         end if;
      end;
   end Try_Any;

   --  Directions in which the objective curves up a little, so that the best
   --  point can be very far away, or there seems to be none. For some of
   --  these problems, rounding errors are larger than the tolerances.
   procedure Try_Nearly_Flat (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 8);
         M      : constant Dimension := Int (0, 3);
         Curve  : constant Long_Float := 10.0 ** Int (-17, -5);
         Model  : Quadratic_Problem (N, M);
         Work   : QP.Workspace (N, M);
         Result : QP.Solve_Result (N, M);
      begin
         Set_Random (Model.Linear);
         Model.Linear.Sense := Minimize;
         Set_Convex (Model.Q, Int (0, N - 1));
         for J in 1 .. N loop
            Model.Q (J, J) := Model.Q (J, J) + Curve;
            if Chance (50) then
               Model.Linear.Lower (J) := -No_Bound;
               Model.Linear.Upper (J) := No_Bound;
            end if;
         end loop;
         QP.Solve (Model, Work, Result, Max_Iterations => 1000);
         Steps := Steps + Result.Iterations;
         if Result.Status in Iteration_Limit | Numerical_Difficulties then
            Unsolved_Flat := Unsolved_Flat + 1;
         end if;
      end;
   end Try_Nearly_Flat;

   --  A little curvature in all directions, as it is often added to a
   --  singular Q: the best point is the only one then. Here it stays where it
   --  was.
   procedure Try_Small_Curve (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (2, 9);
         M      : constant Dimension := Int (0, 2);
         Curve  : constant Long_Float := 10.0 ** Int (-9, -3);
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Planted (Model, Answer, Rank => Int (0, N - 1));
         for J in 1 .. N loop
            Model.Q (J, J) := Model.Q (J, J) + Curve;
            Model.Linear.Cost (J) :=
              Model.Linear.Cost (J) - Curve * Answer.X (J);
         end loop;
         Expect ("QP" & Number'Image & ", a small curvature", Model,
                 Optimal_Verified, Value (Model, Answer.X));
      end;
   end Try_Small_Curve;

   --  The objective falls along Way without end. The factors of Q are nearly
   --  parallel, and each variable is there twice, tied by a row.
   procedure Try_Tied (Number : Positive) is
      Half   : constant := 6;
      Last   : constant := 2 * Half;
      Model  : Quadratic_Problem (Last, Half);
      Way    : Vector (1 .. Half);
      Factor : Vector (1 .. Last);
      Small  : Long_Float;
      Slope  : Long_Float := 0.0;
   begin
      Seed (Number);
      for J in Way'Range loop
         Way (J) := (if J = Half then 1.0 else Long_Float (Int (-3, 3)));
         Model.Linear.Cost (J) := Coeff_Float (Int (-5, 5));
         Slope := Slope + Model.Linear.Cost (J) * Way (J);
         Model.Linear.A (J, J) := 1.0;
         Model.Linear.A (J, Half + J) := -1.0;
      end loop;
      for K in 1 .. Half - 1 loop
         Factor (Half) := 0.0;
         for J in 1 .. Half - 1 loop
            Small := 2.0 ** (-Int (2, 12));
            Small := Small * Long_Float (Int (-3, 3));
            Factor (J) := Small + Long_Float (Int (-3, 3));
            Factor (Half) := Factor (Half) - Factor (J) * Way (J);
         end loop;
         Factor (Half + 1 .. Last) := Factor (1 .. Half);
         for I in Factor'Range loop
            for J in Factor'Range loop
               Model.Q (I, J) := Model.Q (I, J) + Factor (I) * Factor (J);
            end loop;
         end loop;
      end loop;
      Model.Linear.Lower := [others => -No_Bound];
      Model.Linear.Row_Min := [others => 0.0];
      Model.Linear.Row_Max := [others => 0.0];
      if Slope /= 0.0 then
         Expect ("tied QP" & Number'Image, Model, Unbounded_Verified);
      end if;
   end Try_Tied;

   --  A far bound must not keep an answer from being proved. It does in a few
   --  problems with a variable that has no bound, no cost, and no price in
   --  any of its rows.
   procedure Try_Far (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 8);
         M      : constant Dimension := Int (0, 6);
         Rows   : constant Index := Index'Max (M, 1);
         Name   : constant String := "QP" & Number'Image & ", far bounds";
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
         Best   : Long_Float;
         Empty  : Quadratic_Problem (N, Rows);
         Reason : Solution (N, Rows);
         Part   : Dense_Problem (N, Rows);
         Work   : QP.Workspace (N, Rows);
         Result : QP.Solve_Result (N, Rows);
         Other  : Quadratic_Problem (N, Rows);
         Again  : QP.Solve_Result (N, Rows);
      begin
         Set_Planted (Model, Answer, Rank => Int (0, N));
         Best := Value (Model, Answer.X);
         Turn_Around (Model);
         if not Runs_Away (Model) then
            Set_Far_Bounds (Model.Linear);
            Expect (Name, Model, Optimal_Verified, Best, Is_Hard => True);
         end if;
         Set_Infeasible (Empty.Linear, Reason);
         Empty.Linear.Sense := Minimize;
         Set_Convex (Empty.Q, Rank => Int (0, N));
         Turn_Around (Empty);
         Part := Empty.Linear;
         Keep_Needed (Part, Reason.Farkas);
         if not Runs_Away (Part, Is_Empty => True) then
            Set_Far_Bounds (Empty.Linear);
            Expect (Name & ", infeasible", Empty, Infeasible_Verified);
            QP.Solve (Empty, Work, Result);
            Set_Extreme (Other);
            QP.Solve (Other, Work, Again);
            QP.Solve (Empty, Work, Again);
            Check (Again = Result, Name & ": Solve after an extreme problem");
         end if;
      end;
   end Try_Far;

   --  Whether Q curves down along a direction of small whole numbers
   function Has_Bend (Q : Matrix) return Boolean is
      Most : constant := 2.0;
      X    : Vector (Q'Range (1)) := [others => -Most];
      Sum  : Long_Float;
      Last : Natural;
   begin
      loop
         Sum := 0.0;
         for I in X'Range loop
            for J in X'Range loop
               Sum := Sum + X (I) * Q (I, J) * X (J);
            end loop;
         end loop;
         if Sum < 0.0 then
            return True;
         end if;
         Last := 0;
         for J in X'Range loop
            if X (J) < Most then
               X (J) := X (J) + 1.0;
               Last := J;
               exit;
            end if;
            X (J) := -Most;
         end loop;
         exit when Last = 0;
      end loop;
      return False;
   end Has_Bend;

   --  Less than convex in one direction
   procedure Try_Bent (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 5);
         M      : constant Dimension := Int (0, 1);
         Share  : constant Long_Float := 2.0 ** Int (-8, 0);
         Model  : Quadratic_Problem (N, M);
         Other  : Quadratic_Problem (N, M);
         Less   : Matrix (1 .. N, 1 .. N);
         Work   : QP.Workspace (N, M);
         Result : QP.Solve_Result (N, M);
         Again  : QP.Solve_Result (N, M);
         Is_Bent : Boolean;
      begin
         Set_Random (Model.Linear);
         Model.Linear.Sense := Minimize;
         Set_Convex (Model.Q, Int (0, N));
         Set_Convex (Less, 1);
         for I in 1 .. N loop
            for J in 1 .. N loop
               Model.Q (I, J) := Model.Q (I, J) - Share * Less (I, J);
            end loop;
         end loop;
         Is_Bent := Has_Bend (Model.Q);
         Change_Units (Model);
         QP.Solve (Model, Work, Result);
         Check
           ((if Is_Bent then Result.Status = Nonconvex_Objective
             else Result.Status in Optimal_Verified | Infeasible_Verified
               | Unbounded_Verified | Nonconvex_Objective),
            "bent QP" & Number'Image & ": " & Result.Status'Image);
         Other := Model;
         Set_Convex (Other.Q, N);
         QP.Solve (Other, Work, Again);
         QP.Solve (Model, Work, Again);
         Check (Again = Result,
                "bent QP" & Number'Image & ": Solve after another problem");
      end;
   end Try_Bent;

   --  With as many steps as the answer needs, and with fewer
   procedure Try_Limit (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 7);
         M      : constant Dimension := Int (0, 5);
         Name   : constant String := "limited QP" & Number'Image;
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
         Work   : QP.Workspace (N, M);
         Result : QP.Solve_Result (N, M);
         Needed : Natural;
         Limit  : Natural;
         Other  : Quadratic_Problem (N, M);
         Memory : QP.Workspace (N, M);
         Again  : QP.Solve_Result (N, M);
      begin
         Set_Planted (Model, Answer, Rank => Int (0, N));
         Expect (Name, Model, Optimal_Verified, Value (Model, Answer.X));
         QP.Solve (Model, Work, Result);
         QP.Solve_Again (Model, Memory, Again);
         Check (Again = Result, Name & ": Solve_Again with a new workspace");
         if Chance (50) then
            Set_Random (Other.Linear);
            Other.Linear.Sense := Minimize;
            Set_Convex (Other.Q, Rank => Int (0, N));
         else
            --  This leaves the largest and the smallest numbers behind.
            Set_Extreme (Other);
         end if;
         QP.Solve (Other, Memory, Again);
         QP.Solve (Model, Memory, Again);
         Check (Again = Result, Name & ": Solve after another problem");
         QP.Solve (Other, Memory, Again, Max_Iterations => Int (0, 3));
         QP.Solve (Model, Memory, Again);
         Check (Again = Result, Name & ": Solve after another one stopped");
         Needed := Result.Iterations;
         QP.Solve (Model, Work, Result, Max_Iterations => Needed);
         Check (Result.Status = Optimal_Verified,
                Name & ": " & Result.Status'Image & " after all steps");
         if Needed > 0 then
            Limit := Int (0, Needed - 1);
            QP.Solve (Model, Work, Result, Max_Iterations => Limit);
            Check (QP.Is_Stopped (Work) and then Result.Iterations = Limit
                   and then Is_Clear (Model.Linear.Sense, Result),
                   Name & ": " & Result.Status'Image & " after"
                   & Result.Iterations'Image & " steps, not" & Limit'Image);
         end if;
      end;
   end Try_Limit;

   --  Solved in parts of any size, a problem takes the same steps and has the
   --  same answer, to the last bit.
   procedure Try_Parts (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, Most (9, Number));
         M      : constant Dimension := Int (0, Most (8, Number));
         Name   : constant String := "QP" & Number'Image & " in parts";
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
         Work   : QP.Workspace (N, M);
         Whole  : QP.Solve_Result (N, M);
         Memory : QP.Workspace (N, M);
         Part   : QP.Solve_Result (N, M);
         Size   : constant Positive := Int (1, 6);
         Sum    : Natural := 0;
         Best   : Long_Float := 1.0E200;
         Rises  : Boolean := False;
      begin
         if Chance (30) then
            Set_Hard (Model, Answer);
         elsif Chance (50) then
            Set_Planted (Model, Answer, Rank => Int (0, N));
         else
            Set_Random (Model.Linear);
            Model.Linear.Sense := Minimize;
            Set_Convex (Model.Q, Int (0, N));
         end if;
         if Chance (50) then
            Change_Units (Model);
         end if;
         if Chance (50) then
            Turn_Around (Model);
         end if;
         QP.Solve (Model, Work, Whole);
         Check (not QP.Is_Stopped (Memory),
                Name & ": stopped with a new workspace");
         QP.Continue (Model, Memory, Part);
         Check (Part = Whole, Name & ": Continue with a new workspace");
         Fill (Part);
         QP.Solve (Model, Memory, Part, Max_Iterations => Int (0, Size));
         while QP.Is_Stopped (Memory) loop
            Stops := Stops + 1;
            Sum := Sum + Part.Iterations;
            Check (Is_Clear (Model.Linear.Sense, Part),
                   Name & ": something that means nothing is not zero");
            if Part.Status = Feasible_Suboptimal then
               Points := Points + 1;
               Rises := Rises
                 or else Part.Objective
                           > Best + 1.0E-5 * Long_Float'Max (1.0, abs Best);
               Best := Part.Objective;
            end if;
            QP.Continue
              (Model, Memory, Part, Max_Iterations => Int (0, Size));
         end loop;
         if Rises then
            Worse := Worse + 1;
         end if;
         Part.Iterations := Part.Iterations + Sum;
         Check (Part = Whole,
                Name & ": " & Part.Status'Image & " after"
                & Part.Iterations'Image & " steps, not "
                & Whole.Status'Image & " after" & Whole.Iterations'Image);

         --  Nothing to go on with: as if the problem came again
         QP.Continue (Model, Memory, Part);
         QP.Solve_Again (Model, Work, Whole);
         Check (Part = Whole, Name & ": Continue after the end");
      end;
   end Try_Parts;

   procedure Try_Fine (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 7);
         M      : constant Dimension := Int (0, 5);
         Name   : constant String := "QP" & Number'Image & ", exactly";
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Planted (Model, Answer, Rank => Int (0, N));
         Expect (Name, Model, Optimal_Verified, Value (Model, Answer.X),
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
      Model  : Quadratic_Problem (N, M);
      Answer : Solution (N, M);
      Work   : QP.Workspace (N, M);
      Result : QP.Solve_Result (N, M);
      J, I   : Index;
   begin
      Set_Planted (Model, Answer, Rank => Int (0, N));
      QP.Solve (Model, Work, Result);

      --  Nothing has changed: the answer is there at once. Some steps can
      --  correct rounding errors.
      QP.Solve_Again (Model, Work, Result);
      Check (Result.Status = Optimal_Verified and then Result.Iterations <= 4,
             Name & ", the same again:" & Result.Iterations'Image & " steps");
      for Round in 1 .. Rounds loop
         J := Int (1, N);
         Model.Linear.Cost (J) := Coeff_Float (Int (-9, 9));
         Model.Linear.Lower (J) := Coeff_Float (Int (-9, 0));
         Model.Linear.Upper (J) := Coeff_Float (Int (1, 9));
         if M > 0 then
            I := Int (1, M);
            Model.Linear.Row_Min (I) := Coeff_Float (Int (-40, 0));
            Model.Linear.Row_Max (I) := Coeff_Float (Int (1, 40));
         end if;
         QP.Solve_Again (Model, Work, Result);
         Steps := Steps + Result.Iterations;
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
      Try_Rounds ("QP" & Number'Image, N => Int (1, 6), M => Int (0, 5),
                  Rounds => 3);
   end Try_Again;

   --  The same with changes of other kinds, and in units of their own. What
   --  Solve_Again cannot answer then, Solve could not either, but for a few.
   procedure Try_Changes (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 9);
         M      : constant Dimension := Int (0, 7);
         Model  : Quadratic_Problem (N, M);
         Work   : QP.Workspace (N, M);
         Result : QP.Solve_Result (N, M);
      begin
         Set_Random (Model.Linear);
         Model.Linear.Sense := Minimize;
         Set_Convex (Model.Q, Rank => Int (0, N));
         Change_Units (Model);
         if Chance (25) then
            Model.Linear.Cost := [others => 0.0];
         end if;
         QP.Solve (Model, Work, Result);
         for Round in 1 .. 4 loop
            Change (Model.Linear);
            QP.Solve_Again (Model, Work, Result);
            Steps := Steps + Result.Iterations;
            if Result.Status in Feasible_Suboptimal | Numerical_Difficulties
            then
               Unsolved_Again := Unsolved_Again + 1;
            end if;
         end loop;
      end;
   end Try_Changes;

   --  Numbers that become smaller with each step, and each of them is to be
   --  right by itself: it is all that some of the prices consist of.
   procedure Try_Steps (Number : Positive; Length : Index) is
   begin
      Seed (Number);
      for Is_Track in Boolean loop
         declare
            Name   : constant String := "QP" & Number'Image
              & (if Is_Track then ", a track" else ", a control");
            Model  : Quadratic_Problem (3 * Length, 2 * Length);
            Work   : QP.Workspace (3 * Length, 2 * Length);
            Result : QP.Solve_Result (3 * Length, 2 * Length);
         begin
            if Is_Track then
               Set_Track (Model);
            else
               Set_Control (Model);
            end if;
            QP.Solve (Model, Work, Result);
            Steps_In_Steps := Steps_In_Steps + Result.Iterations;
            Check (Result.Status = Optimal_Verified,
                   Name & ": " & Result.Status'Image & " after"
                   & Result.Iterations'Image & " steps");
         end;
      end loop;
   end Try_Steps;

   --  Too hard for most answers: this is about the numbers on the way, none
   --  of which may overflow. The status passes the check that it has passed
   --  in the solver.
   procedure Try_Extreme (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 12);
         M      : constant Index := Int (1, 12);
         Model  : Quadratic_Problem (N, M);
         Work   : QP.Workspace (N, M);
         Result : QP.Solve_Result (N, M);
      begin
         Set_Extreme (Model);
         QP.Solve (Model, Work, Result);
         Check (QP.Is_Proved (Model, Result, Default_Tolerances),
                "extreme QP" & Number'Image & ": " & Result.Status'Image);
         Model.Linear.Cost (1) := Model.Linear.Cost (N);
         Model.Linear.Lower (1) := -No_Bound;
         QP.Solve_Again (Model, Work, Result);
         Check (QP.Is_Proved (Model, Result, Default_Tolerances),
                "extreme QP" & Number'Image & ", again: "
                & Result.Status'Image);
      end;
   end Try_Extreme;

   procedure Try (Number : Positive) is
   begin
      Try_Hard (Number);
      Try_Any (Number);
      Try_Nearly_Flat (Number);
      Try_Far (Number);
      Try_Small_Curve (Number);
      Try_Bent (Number);
      Try_Limit (Number);
      Try_Parts (Number);
      Try_Fine (Number);
      Try_Again (Number);
      Try_Changes (Number);
      Try_Extreme (Number);
   end Try;

   procedure Run is
   begin
      Seed (5);
      Test_Known;
      Test_Small_Pivots;
      if Checks_Contracts then
         for Number in 1 .. 5 loop
            Try (Number);
         end loop;
         Try_Tied (1);
         Try_Steps (1, Length => 6);
      else
         --  More pivots with one tableau than until it is computed again
         Try_Rounds ("many rounds", N => 4, M => 3, Rounds => 200);
         for Number in 1 .. 20_000 loop
            Try (Number);
         end loop;
         for Number in 1 .. 2_000 loop
            Try_Tied (Number);
         end loop;
         for Number in 1 .. 600 loop
            Try_Steps (Number, Length => 6);
            Try_Steps (Number, Length => 30 + Number mod 11);
         end loop;
         Check (Steps_In_Steps <= 33_800,
                "a slower method for problems in steps:"
                & Steps_In_Steps'Image & " steps");
         --  Here a number would go below the range of the dictionary. In some
         --  of those before, one would go above it.
         Try_Extreme (33_302);
         Check (Stops >= 99_800 and then Points >= 47_700
                and then Worse = 0,
                "parts with a limit:" & Stops'Image & ", with a point:"
                & Points'Image & ", with points that get worse:"
                & Worse'Image);
         Check (Steps <= 1_124_700,
                "a slower method:" & Steps'Image & " steps");
         Check (Unsolved <= 14 and then Unsolved_Fine <= 25
                and then Unsolved_Flat <= 2_307
                and then Unsolved_Again <= 181,
                "problems without an answer:" & Unsolved'Image
                & Unsolved_Fine'Image & Unsolved_Flat'Image
                & Unsolved_Again'Image);
      end if;
      Report ("qp");
   end Run;

end QP_Tests;
