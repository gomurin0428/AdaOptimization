pragma Ada_2022;

with Optimization.Certificates;
with Optimization.Linalg_Tests;
with Optimization.Types;
with Sample_Problems;
with Test_Support;

--  The checker by itself: it accepts answers that are right and none in
--  which a single number was changed. In this build the postconditions run,
--  too: whatever it accepts is evaluated again in exact rational arithmetic.
package body Certificate_Tests is
   use Optimization;
   use Optimization.Certificates;
   use Optimization.Types;
   use Sample_Problems;
   use Test_Support;

   No_Bound : constant := Infinity_Bound;

   --  Changes one number after the other in an answer that proves its
   --  problem solved.
   generic
      type Problem (<>) is private;
      with function Has_Cost (Model : Problem; J : Index) return Boolean;
      with function Verify (Model : Problem; Answer : Solution)
        return Boolean;
   procedure Tamper (Model : Problem; Answer : Solution; Name : String);

   procedure Tamper (Model : Problem; Answer : Solution; Name : String) is
      Changed : Solution := Answer;
      Size    : constant Long_Float :=
        Long_Float'Max (1.0, abs Answer.Objective);
   begin
      for Change in 1 .. 2 loop
         declare
            Step : constant Long_Float := (if Change = 1 then 1.0 else -1.0);
         begin
            for J in Answer.X'Range loop
               if Has_Cost (Model, J) then
                  Changed.X (J) := Answer.X (J) + Step;
                  Check (not Verify (Model, Changed),
                         Name & ": accepts another X" & J'Image);
                  Changed.X (J) := Answer.X (J);
               end if;
            end loop;
            for I in Answer.Row_Dual'Range loop
               Changed.Row_Dual (I) := Answer.Row_Dual (I) + Step;
               Check (not Verify (Model, Changed),
                      Name & ": accepts another Row_Dual" & I'Image);
               Changed.Row_Dual (I) := Answer.Row_Dual (I);
            end loop;
            Changed.Objective := Answer.Objective + Step * 1.0E-5 * Size;
            Check (not Verify (Model, Changed),
                   Name & ": accepts another objective");
            Changed.Objective := Answer.Objective;
            Changed.Dual_Bound := Answer.Dual_Bound + Step * 1.0E-5 * Size;
            Check (not Verify (Model, Changed),
                   Name & ": accepts another bound");
            Changed.Dual_Bound := Answer.Dual_Bound;
         end;
      end loop;
      Check (Verify (Model, Changed), Name & ": the answer is gone");
   end Tamper;

   function Has_Cost (Model : Dense_Problem; J : Index) return Boolean is
     (Model.Cost (J) /= 0.0);

   function Verify (Model : Dense_Problem; Answer : Solution) return Boolean
   is
     (Verify_LP_Optimal (Model, Answer));

   procedure Tamper_LP is new Tamper (Dense_Problem, Has_Cost, Verify);

   --  A step of one along X (J) changes the value of a quadratic objective by
   --  its slope there plus or minus half of the curvature, which can be
   --  nothing. It is something in every case if there is no curvature.
   function Has_Cost (Model : Quadratic_Problem; J : Index) return Boolean is
     (Model.Linear.Cost (J) /= 0.0
      and then
      (for all I in 1 .. Model.Num_Vars => Model.Q (I, J) = 0.0));

   function Verify (Model : Quadratic_Problem; Answer : Solution)
      return Boolean
   is
     (Verify_QP_Optimal (Model, Answer));

   procedure Tamper_QP is new Tamper (Quadratic_Problem, Has_Cost, Verify);

   -------------
   -- Planted --
   -------------

   procedure Try_Planted (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 7);
         M      : constant Dimension := Int (0, 6);
         Name   : constant String := "planted LP" & Number'Image;
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Planted (Model, Answer);
         Certify (Model, Answer);
         Check (Answer.Status = Optimal_Verified, Name & " not proved");
         Check
           (Verify_Feasible (Model, Answer.X)
            and then Verify_Objective
                       (Model, Answer.X, Answer.Objective, 1.0E-9)
            and then Verify_Gap
                       (Model.Sense, Answer.Objective, Answer.Dual_Bound,
                        1.0E-9),
            Name & ": a part of it not proved");
         Tamper_LP (Model, Answer, Name);

         --  Another problem: a little less cost for something in use
         Model.Cost (1) := Model.Cost (1) + 1.0;
         Check (not Verify_LP_Optimal (Model, Answer),
                Name & ": accepted for other costs");
      end;
   end Try_Planted;

   procedure Try_Planted_QP (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 6);
         M      : constant Dimension := Int (0, 5);
         Name   : constant String := "planted QP" & Number'Image;
         Model  : Quadratic_Problem (N, M);
         Answer : Solution (N, M);
      begin
         Set_Planted (Model, Answer, Rank => Int (0, N));
         Certify (Model, Answer);
         Check (Answer.Status = Optimal_Verified, Name & " not proved");
         Tamper_QP (Model, Answer, Name);
      end;
   end Try_Planted_QP;

   procedure Try_Infeasible (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 7);
         M      : constant Index := Int (1, 6);
         Name   : constant String := "infeasible" & Number'Image;
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
         Proof  : Vector (1 .. M);
      begin
         Set_Infeasible (Model, Answer);
         Proof := Answer.Farkas;
         Check (Verify_Infeasible (Model, Answer), Name & " not proved");
         Answer.Farkas := [others => 0.0];
         Check (not Verify_Infeasible (Model, Answer),
                Name & ": proved by nothing");
         for I in Proof'Range loop
            Answer.Farkas (I) := -Proof (I);
         end loop;
         Check (not Verify_Infeasible (Model, Answer),
                Name & ": proved by the opposite");
         Answer.Farkas := Proof;

         --  A multiplier for a bound that is not there
         Model.Row_Max (M) := No_Bound;
         Check (not Verify_Infeasible (Model, Answer),
                Name & ": proved without the bound of its last row");
      end;
   end Try_Infeasible;

   procedure Try_Unbounded (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 7);
         M      : constant Dimension := Int (0, 6);
         Name   : constant String := "unbounded" & Number'Image;
         Model  : Dense_Problem (N, M);
         Answer : Solution (N, M);
         Ray, X : Vector (1 .. N);
      begin
         Set_Unbounded (Model, Answer);
         Ray := Answer.Ray;
         X := Answer.X;
         Check (Verify_Unbounded (Model, Answer), Name & " not proved");
         Answer.Ray := [others => 0.0];
         Check (not Verify_Unbounded (Model, Answer),
                Name & ": proved by nothing");
         for J in Ray'Range loop
            Answer.Ray (J) := -Ray (J);
         end loop;
         Check (not Verify_Unbounded (Model, Answer),
                Name & ": proved by the opposite");
         Answer.Ray := Ray;
         if Ray (1) > 0.0 then
            Model.Upper (1) := X (1) + 1.0E6;
         else
            Model.Lower (1) := X (1) - 1.0E6;
         end if;
         Check (not Verify_Unbounded (Model, Answer),
                Name & ": proved across a bound");
         if Ray (1) > 0.0 then
            Model.Upper (1) := No_Bound;
         else
            Model.Lower (1) := -No_Bound;
         end if;
         if Has_Lower (Model.Lower (1)) then
            Answer.X (1) := Model.Lower (1) - 1.0;
            Check (not Verify_Unbounded (Model, Answer),
                   Name & ": proved from a point below the bounds");
         end if;
         if Has_Upper (Model.Upper (1)) then
            Answer.X (1) := Model.Upper (1) + 1.0;
            Check (not Verify_Unbounded (Model, Answer),
                   Name & ": proved from a point above the bounds");
         end if;
      end;
   end Try_Unbounded;

   --  Whole numbers of up to ten digits in all: a row is right, or wrong by
   --  one at least, which no tolerance may hide.
   procedure Try_Row (Number : Positive) is
      subtype Whole is Long_Long_Integer;
   begin
      Seed (Number);
      declare
         N           : constant Index := Int (1, 7);
         Name        : constant String := "a row" & Number'Image;
         Size        : constant Positive := 10 ** Int (0, 8);
         Model       : Dense_Problem (N, 1);
         X           : Vector (1 .. N);
         A           : Integer;
         Value       : Whole := 0;
         Least, Most : Whole := 0;  --  within the bounds of the variables
         Low, High   : Whole;       --  the bounds of the row
      begin
         for J in X'Range loop
            A := (if Chance (20) then 0 else Int (-Size, Size));
            Model.A (1, J) := Long_Float (A);
            X (J) := Long_Float (Int (-9, 9));
            Model.Lower (J) := X (J) - Long_Float (Int (0, 2));
            Model.Upper (J) := X (J) + Long_Float (Int (0, 2));
            Value := Value + Whole (A) * Whole (X (J));
            Least := Least + Whole'Min (Whole (A) * Whole (Model.Lower (J)),
                                        Whole (A) * Whole (Model.Upper (J)));
            Most := Most + Whole'Max (Whole (A) * Whole (Model.Lower (J)),
                                      Whole (A) * Whole (Model.Upper (J)));
            if A = 0 and then Chance (50) then
               Model.Lower (J) := -No_Bound;
               Model.Upper (J) := No_Bound;
            end if;
         end loop;
         Low := (if Chance (50) then Value else Most) + Whole (Int (-2, 2));
         High := (if Chance (50) then Value else Least) + Whole (Int (-2, 2));
         Model.Row_Min := [Long_Float (Low)];
         Model.Row_Max := [Long_Float (High)];
         Check (Verify_Row (Model, X, 1, Default_Tolerances)
                  = (Value in Low .. High),
                Name & ": holds");
         Check (Verify_Out_Of_Reach (Model, 1, Default_Tolerances)
                  = (Most < Low or else Least > High),
                Name & ": out of reach");

         --  A bound that is absent does not count.
         Model.Row_Min := [-No_Bound];
         Check (Verify_Row (Model, X, 1, Default_Tolerances)
                  = (Value <= High)
                and then Verify_Out_Of_Reach (Model, 1, Default_Tolerances)
                  = (Least > High),
                Name & ": no lower bound");
         Model.Row_Min := [Long_Float (Low)];
         Model.Row_Max := [No_Bound];
         Check (Verify_Row (Model, X, 1, Default_Tolerances)
                  = (Value >= Low)
                and then Verify_Out_Of_Reach (Model, 1, Default_Tolerances)
                  = (Most < Low),
                Name & ": no upper bound");
         Model.Row_Min := [-No_Bound];
         Check (Verify_Row (Model, X, 1, Default_Tolerances)
                and then
                  not Verify_Out_Of_Reach (Model, 1, Default_Tolerances),
                Name & ": no bound");
      end;
   end Try_Row;

   --  Variables that lack one bound or both. A row far away is out of reach if
   --  each of them has the one that counts. Only far away: the leeway for
   --  rounding errors is that of the largest point, and no bound counts as
   --  Infinity_Bound there.
   procedure Try_Open_Row (Number : Positive) is
      Far : constant := 1.0E19;
   begin
      Seed (Number);
      declare
         N                   : constant Index := Int (1, 4);
         Model               : Dense_Problem (N, 1);
         Has_Least, Has_Most : Boolean := True;
      begin
         for J in 1 .. N loop
            Model.A (1, J) := Long_Float (Int (-2, 2));
            Model.Lower (J) := Long_Float (Int (-9, 0));
            Model.Upper (J) := Long_Float (Int (0, 9));
            if Chance (30) then
               Model.Lower (J) := -Infinity_Bound;
               Has_Least := Has_Least and then Model.A (1, J) <= 0.0;
               Has_Most := Has_Most and then Model.A (1, J) >= 0.0;
            end if;
            if Chance (30) then
               Model.Upper (J) := Infinity_Bound;
               Has_Least := Has_Least and then Model.A (1, J) >= 0.0;
               Has_Most := Has_Most and then Model.A (1, J) <= 0.0;
            end if;
         end loop;
         Model.Row_Max := [-Far];
         Check
           (Verify_Out_Of_Reach (Model, 1, Default_Tolerances) = Has_Least,
            "an open row" & Number'Image & ", far below");
         Model.Row_Min := [Far];
         Model.Row_Max := [Infinity_Bound];
         Check
           (Verify_Out_Of_Reach (Model, 1, Default_Tolerances) = Has_Most,
            "an open row" & Number'Image & ", far above");
      end;
   end Try_Open_Row;

   --  Of a point that is the only one left, one of the two is True, whatever
   --  the numbers are.
   procedure Try_Last_Point (Number : Positive) is
   begin
      Seed (Number);
      declare
         N     : constant Index := Int (1, 7);
         Name  : constant String := "the last point" & Number'Image;
         Model : Dense_Problem (N, 1);
         X     : Vector (1 .. N);
         Sum   : Long_Float := 0.0;
         Size  : Long_Float := 1.0;
         Step  : Long_Float;
      begin
         for J in X'Range loop
            Model.A (1, J) := (2.0 * Real - 1.0) * 10.0 ** Int (-3, 8);
            X (J) := (2.0 * Real - 1.0) * 10.0 ** Int (-3, 3);
            Model.Lower (J) := X (J);
            Model.Upper (J) := X (J);
            Sum := Sum + Model.A (1, J) * X (J);
            Size := Size + abs (Model.A (1, J) * X (J));
         end loop;
         Step := Size * Real * 10.0 ** Int (-17, 0);
         if Chance (50) then
            Model.Row_Min := [Sum + Step];
         else
            Model.Row_Max := [Sum - Step];
         end if;
         Check (Verify_Row (Model, X, 1, Default_Tolerances)
                or else Verify_Out_Of_Reach (Model, 1, Default_Tolerances),
                Name & ": neither inside nor outside");
      end;
   end Try_Last_Point;

   -----------------
   -- Small cases --
   -----------------

   --  How far a row lets a point be beyond its bound: 1.0E-7, and 1.0E-11 of
   --  the sizes of its terms and of the bound
   procedure Test_Rows is
      Model : Dense_Problem (2, 1);

      --  A point with the value Bound + Excess: as the only one that the
      --  bounds of its variable leave, too, and with the opposite signs
      procedure Try
        (Bound, Excess : Long_Float; Holds, Is_Out : Boolean)
      is
         One  : Dense_Problem (1, 1);
         X    : Vector (1 .. 1);
         Name : constant String :=
           "a value" & Excess'Image & " beyond" & Bound'Image;
      begin
         for Sign in 0 .. 1 loop
            for Is_Least in Boolean loop
               X (1) := (if Is_Least then -(Bound + Excess)
                         else Bound + Excess);
               One.A := [[1.0]];
               if Sign = 1 then
                  X (1) := -X (1);
                  One.A := [[-1.0]];
               end if;
               One.Lower (1) := X (1);
               One.Upper (1) := X (1);
               One.Row_Min := [(if Is_Least then -Bound else -No_Bound)];
               One.Row_Max := [(if Is_Least then No_Bound else Bound)];
               Check
                 (Verify_Row (One, X, 1, Default_Tolerances) = Holds, Name);
               Check
                 (Verify_Out_Of_Reach (One, 1, Default_Tolerances) = Is_Out,
                  Name & " that nothing else is left of");
            end loop;
         end loop;
      end Try;
   begin
      Try (0.0, 4.9E-8, Holds => True, Is_Out => False);
      Try (0.0, 5.1E-8, Holds => True, Is_Out => True);
      Try (0.0, 9.9E-8, Holds => True, Is_Out => True);
      Try (0.0, 1.01E-7, Holds => False, Is_Out => True);
      Try (2.0E7, 1.9E-4, Holds => True, Is_Out => False);
      Try (2.0E7, 2.1E-4, Holds => True, Is_Out => True);
      Try (2.0E7, 3.9E-4, Holds => True, Is_Out => True);
      Try (2.0E7, 4.1E-4, Holds => False, Is_Out => True);

      --  Two things with one unit too much in all: for the tolerance that is
      --  relative to the bound, both fit.
      Model.A := [[1.0E7, 10_000_001.0]];
      Model.Row_Max := [2.0E7];
      Model.Upper := [1.0, 1.0];
      Check (Verify_Feasible (Model, [1.0, 1.0])
             and then
               not Verify_Row (Model, [1.0, 1.0], 1, Default_Tolerances)
             and then Verify_Row (Model, [0.0, 1.0], 1, Default_Tolerances),
             "one unit too much");
      Check (not Verify_Out_Of_Reach (Model, 1, Default_Tolerances),
             "room for one of them");
      Model.Lower := [1.0, 1.0];
      Check (Verify_Out_Of_Reach (Model, 1, Default_Tolerances),
             "no room for both");
      Model.Lower := [-No_Bound, 1.0];
      Check (not Verify_Out_Of_Reach (Model, 1, Default_Tolerances),
             "room, without a lower bound");

      --  The largest numbers there are
      Model.A := [[1.0E15, 1.0E15]];
      Model.Lower := [1.0E19, 1.0E19];
      Model.Upper := [1.0E19, 1.0E19];
      Check (Verify_Out_Of_Reach (Model, 1, Default_Tolerances)
             and then
               not Verify_Row (Model, [1.0E150, 1.0E150], 1,
                               Default_Tolerances),
             "a row of huge numbers");
   end Test_Rows;

   --  Minimize X (1) + X (2) subject to X (1) + 2 X (2) >= 3: X = (0, 1.5)
   procedure Test_Limits is
      Model  : Dense_Problem (2, 1);
      Answer : Solution (2, 1);
      Bound  : Finite_Float;
      Proved : Boolean;
   begin
      Model.Cost := [1.0, 1.0];
      Model.A := [[1.0, 2.0]];
      Model.Row_Min := [3.0];
      Answer.X := [0.0, 1.5];
      Answer.Row_Dual := [0.5];
      Certify (Model, Answer);
      Check (Answer.Status = Optimal_Verified
             and then Answer.Objective = 1.5
             and then Answer.Dual_Bound in 1.5 - 1.0E-13 .. 1.5,
             "a problem with two variables");

      --  Just inside of the tolerances, and just outside
      Answer.X (2) := 1.5 - 1.4E-7;
      Check (Verify_Feasible (Model, Answer.X), "a violation of 2.8E-7");
      Answer.X (2) := 1.5 - 1.6E-7;
      Check (not Verify_Feasible (Model, Answer.X), "a violation of 3.2E-7");
      Answer.X (2) := 1.5;

      --  A multiplier for a row that has no such bound
      Get_Dual_Bound (Model, [0.5], 1.0E-7, Bound, Proved);
      Check (Proved and then Bound in 1.5 - 1.0E-13 .. 1.5, "a dual bound");
      Get_Dual_Bound (Model, [-0.5], 1.0E-7, Bound, Proved);
      Check (not Proved, "a bound from an absent bound");
      Get_Dual_Bound (Model, [0.75], 1.0E-7, Bound, Proved);
      Check (not Proved, "a bound from prices that are too high");

      --  The least X (1) + 2 X (2) is -15 if both are at least -5, whatever
      --  upper bound the row has: a price of 1 for the lower bound that it
      --  lacks would prove 0.
      Model.Cost := [1.0, 2.0];
      Model.Lower := [-5.0, -5.0];
      Model.Row_Min := [-No_Bound];
      Model.Row_Max := [3.0];
      Get_Dual_Bound (Model, [0.0], 1.0E-7, Bound, Proved);
      Check (Proved and then Bound in -15.0 - 1.0E-12 .. -15.0,
             "a dual bound from the variables alone");
      Get_Dual_Bound (Model, [1.0], 1.0E-7, Bound, Proved);
      Check (not Proved, "a bound from an absent lower bound");

      --  Values that rounding decides about are not accepted: the sum
      --  0.1 + 0.2 of the floating-point numbers is not 0.3.
      Model.Cost := [1.0, 1.0];
      Model.A := [[1.0, 1.0]];
      Model.Row_Max := [No_Bound];
      Check (Verify_Objective (Model, [0.1, 0.2], 0.3, 1.0E-14),
             "a sum within the tolerance");
      Check (not Verify_Objective (Model, [0.1, 0.2], 0.3 + 1.0E-13, 1.0E-14),
             "a sum outside of the tolerance");

      --  Where there is no bound, a value may be larger than one can be.
      Model.Lower := [-No_Bound, -No_Bound];
      Check (Verify_Feasible (Model, [1.0E22, 0.0])
             and then Verify_Feasible (Model, [-1.0E22, 0.0]),
             "a point that is far away");

      --  The largest numbers there are do not overflow.
      Model.Cost := [1.0E15, -1.0E15];
      Model.A := [[1.0E15, 1.0E15]];
      Answer.X := [1.0E150, 1.0E150];
      Certify (Model, Answer);
      Check (Answer.Status = Numerical_Difficulties, "huge numbers");
   end Test_Limits;

   --  The multipliers of other solvers are often not quite zero where they
   --  should be. One that would need an absent bound is taken for zero.
   procedure Test_Noise is
      Model  : Dense_Problem (2, 2);
      Bowl   : Quadratic_Problem (2, 2);
      Answer : Solution (2, 2);
      Sign   : Long_Float;
   begin
      --  The least X (1) + X (2) with X (1) + 2 X (2) >= 3, and a second row
      --  with one bound that X = (0, 1.5) is far from
      Model.A := [[1.0, 2.0], [1.0, 0.0]];
      Model.Row_Min (1) := 3.0;
      Answer.X := [0.0, 1.5];
      for Sense in Objective_Sense loop
         Sign := (if Sense = Minimize then 1.0 else -1.0);
         Model.Sense := Sense;
         Model.Cost := [Sign, Sign];
         for Is_Least in Boolean loop
            Model.Row_Min (2) := (if Is_Least then -5.0 else -No_Bound);
            Model.Row_Max (2) := (if Is_Least then No_Bound else 5.0);
            Answer.Row_Dual :=
              [0.5 * Sign, (if Is_Least then -Sign else Sign) * 1.0E-20];
            Certify (Model, Answer);
            Check (Answer.Status = Optimal_Verified
                   and then Answer.Row_Dual = [0.5 * Sign, 0.0],
                   "a multiplier that is almost zero, " & Sense'Image
                   & Is_Least'Image);
         end loop;
      end loop;

      --  The lowest point of a bowl with X (1) + X (2) >= 2, and such a row
      Bowl.Q := [[1.0, 0.0], [0.0, 1.0]];
      Bowl.Linear.A := [[1.0, 1.0], [1.0, 0.0]];
      Bowl.Linear.Row_Min (1) := 2.0;
      Answer.X := [1.0, 1.0];
      for Is_Least in Boolean loop
         Bowl.Linear.Row_Min (2) := (if Is_Least then -5.0 else -No_Bound);
         Bowl.Linear.Row_Max (2) := (if Is_Least then No_Bound else 5.0);
         Answer.Row_Dual :=
           [1.0, (if Is_Least then -1.0E-20 else 1.0E-20)];
         Certify (Bowl, Answer);
         Check (Answer.Status = Optimal_Verified
                and then Answer.Row_Dual = [1.0, 0.0],
                "a multiplier that is almost zero in a bowl, "
                & Is_Least'Image);
      end loop;
   end Test_Noise;

   --  Numbers so different in size that a small part of one is more than all
   --  of another: a tolerance must not hide that a claim is wrong.
   procedure Test_Sizes is
      One   : Dense_Problem (1, 1);
      Point : Solution (1, 1);
      Two   : Dense_Problem (2, 2);
      Pair  : Solution (2, 2);
      Bowl  : Quadratic_Problem (1, 0);
   begin
      --  Maximize 2.0E7 X (1), with X (1) <= 5 as a row
      One.Sense := Maximize;
      One.Cost := [2.0E7];
      One.A := [[1.0]];
      One.Row_Max := [5.0];
      Check (not Verify_Unbounded (One, X => [0.0], Ray => [1.0]),
             "without end, across a row");

      --  Half of 1.0E-8 X (1) ** 2, minus X (1): least at 1.0E8
      Bowl.Q := [[1.0E-8]];
      Bowl.Linear.Cost := [-1.0];
      Check (not Verify_Unbounded (Bowl, X => [0.0], Ray => [1.0]),
             "without end, up a curve");

      --  Minimize 1.0E6 X (1), with 1.0E-3 X (1) >= 1.0E-6. The least value
      --  is 1000; a point that the tolerance of the row lets pass has 901.
      One := (1, 1, Minimize, Cost => [1.0E6], Lower => [0.0],
              Upper => [No_Bound], A => [[1.0E-3]], Row_Min => [1.0E-6],
              Row_Max => [No_Bound]);
      Point.X := [9.01E-4];
      Point.Row_Dual := [1.0E9];
      Certify (One, Point);
      Check (Verify_Feasible (One, Point.X)
             and then Point.Status = Numerical_Difficulties,
             "a value better than its bound");
      Point.X := [1.0E-3];
      Certify (One, Point);
      Check (Point.Status = Optimal_Verified, "the least value");
      for Sense in Objective_Sense loop
         Check (Verify_Gap (Sense, 100.0, 100.9, 0.01)
                and then Verify_Gap (Sense, 100.0, 99.1, 0.01)
                and then not Verify_Gap (Sense, 100.0, 101.1, 0.01)
                and then not Verify_Gap (Sense, 100.0, 98.9, 0.01),
                "a gap of one percent");
      end loop;

      --  X (1) + X (2) >= 2.0E7
      Two.A := [[1.0, 1.0], [0.0, 0.0]];
      Two.Row_Min (1) := 2.0E7;
      Pair.Farkas := [1.0, 0.0];
      Check (not Verify_Infeasible (Two, Pair),
             "infeasible, but for large numbers");
      Two.Upper := [9.0E6, 9.0E6];
      Check (Verify_Infeasible (Two, Pair),
             "infeasible, and the numbers are not that large");
      Two.Upper := [No_Bound, No_Bound];

      --  Two equations that only the tolerance reconciles, and two that not
      --  even the tolerance does
      Two.A := [others => [1.0, 2.0]];
      Two.Row_Min := [3.0, 3.0000002];
      Two.Row_Max := [3.0, 3.0000002];
      Pair.Farkas := [-1.0, 1.0];
      Check (Verify_Feasible (Two, [0.0, 1.5])
             and then not Verify_Infeasible (Two, Pair),
             "feasible and infeasible");
      Two.Row_Min (2) := 3.000001;
      Two.Row_Max (2) := 3.000001;
      Check (Verify_Infeasible (Two, Pair), "only infeasible");

      --  Maximize 200 X (1) + 8.0E-8 X (2), with X (1) <= 100 and
      --  X (2) <= 1.0E7 as rows: the second cost is worth 0.8.
      Two.Sense := Maximize;
      Two.Cost := [200.0, 8.0E-8];
      Two.A := [[1.0, 0.0], [0.0, 1.0]];
      Two.Row_Min := [-No_Bound, -No_Bound];
      Two.Row_Max := [100.0, 1.0E7];
      Pair.X := [100.0, 0.0];
      Pair.Row_Dual := [200.0, 0.0];
      Certify (Two, Pair);
      Check (Pair.Status = Numerical_Difficulties, "a small cost, ignored");
      Pair.X := [100.0, 1.0E7];
      Pair.Row_Dual := [200.0, 8.0E-8];
      Certify (Two, Pair);
      Check (Pair.Status = Optimal_Verified
             and then abs (Pair.Objective - 20_000.8) <= 1.0E-9,
             "a small cost");
   end Test_Sizes;

   --  What the certificates of a quadratic program mean depends on a Q that
   --  is symmetric and on a minimization.
   procedure Test_Quadratic_Form is
      Right  : Quadratic_Problem (2, 0);
      Model  : Quadratic_Problem (2, 0);
      Answer : Solution (2, 0);

      function Is_Endless return Boolean is
        (Verify_Unbounded (Model, [0.0, 0.0], [1.0, 0.0]));
   begin
      Right.Q := [[1.0, 0.0], [0.0, 1.0]];
      Certify (Right, Answer);
      Check (Answer.Status = Optimal_Verified, "the bottom of a bowl");
      Model := Right;
      Model.Q (1, 2) := 0.5;
      Check (not Verify_QP_Optimal (Model, Answer),
             "optimal for a Q that is not symmetric");
      Model := Right;
      Model.Linear.Sense := Maximize;
      Check (not Verify_QP_Optimal (Model, Answer),
             "the least value of a maximization");

      Right.Q := [others => [others => 0.0]];
      Right.Linear.Cost := [-1.0, 0.0];
      Model := Right;
      Check (Is_Endless, "down a slope");
      Model.Q (1, 2) := 0.5;
      Check (not Is_Endless, "without end for a Q that is not symmetric");
      Model := Right;
      Model.Linear.Sense := Maximize;
      Check (not Is_Endless, "down in a maximization");
   end Test_Quadratic_Form;

   procedure Test_Nonconvex is
      Model : Quadratic_Problem (2, 0);
   begin
      Model.Q := [[1.0, 2.0], [2.0, 1.0]];
      Check (Verify_Nonconvex (Model, [1.0, -1.0]), "a curve down");
      Check (not Verify_Nonconvex (Model, [1.0, 1.0]), "a curve up");
      Check (not Verify_Nonconvex (Model, [0.0, 0.0]), "no direction");

      --  Convex, and flat along (1, 1)
      Model.Q := [[1.0, -1.0], [-1.0, 1.0]];
      Check (not Verify_Nonconvex (Model, [1.0, 1.0]), "a flat direction");
      Model.Linear.Cost := [-1.0, -1.0];
      Check (Verify_Unbounded (Model, [0.0, 0.0], [1.0, 1.0]),
             "down a flat direction");
      Check (not Verify_Unbounded (Model, [0.0, 0.0], [1.0, 0.0]),
             "down a direction that curves up");
      Model.Linear.Upper (2) := 5.0;
      Check (not Verify_Unbounded (Model, [0.0, 0.0], [1.0, 1.0]),
             "down to a bound");
   end Test_Nonconvex;

   procedure Try (Number : Positive) is
   begin
      Try_Planted (Number);
      Try_Planted_QP (Number);
      Try_Infeasible (Number);
      Try_Unbounded (Number);
      Try_Row (Number);
      Try_Open_Row (Number);
      Try_Last_Point (Number);
   end Try;

   procedure Run is
   begin
      Seed (1);
      Test_Limits;
      Test_Noise;
      Test_Rows;
      Test_Sizes;
      Test_Quadratic_Form;
      Test_Nonconvex;
      Linalg_Tests.Run;
      for Number in 1 .. (if Checks_Contracts then 20 else 5000) loop
         Try (Number);
      end loop;
      Report ("certificates");
   end Run;

end Certificate_Tests;
