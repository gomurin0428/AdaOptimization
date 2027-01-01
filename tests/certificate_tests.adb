pragma Ada_2022;

with Optimization.Certificates;
with Optimization.Linalg;
with Optimization.Spec;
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
         Model.Upper (1) := X (1) + 1.0E6;
         Check (not Verify_Unbounded (Model, Answer),
                Name & ": proved across a bound");
         Model.Upper (1) := No_Bound;
         if Has_Lower (Model.Lower (1)) then
            Answer.X (1) := Model.Lower (1) - 1.0;
            Check (not Verify_Unbounded (Model, Answer),
                   Name & ": proved from a point outside the bounds");
         end if;
      end;
   end Try_Unbounded;

   -----------------
   -- Small cases --
   -----------------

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

      --  Values that rounding decides about are not accepted: the sum
      --  0.1 + 0.2 of the floating-point numbers is not 0.3.
      Model.Cost := [1.0, 1.0];
      Model.A := [[1.0, 1.0]];
      Model.Row_Min := [-No_Bound];
      Check (Verify_Objective (Model, [0.1, 0.2], 0.3, 1.0E-14),
             "a sum within the tolerance");
      Check (not Verify_Objective (Model, [0.1, 0.2], 0.3 + 1.0E-13, 1.0E-14),
             "a sum outside of the tolerance");

      --  The largest numbers there are do not overflow.
      Model.Cost := [1.0E15, -1.0E15];
      Model.A := [[1.0E15, 1.0E15]];
      Answer.X := [1.0E150, 1.0E150];
      Certify (Model, Answer);
      Check (Answer.Status = Numerical_Difficulties, "huge numbers");
   end Test_Limits;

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

   --  The enclosures behind all of it. The test build does not run the
   --  postconditions of Optimization.Linalg, so that they are repeated here.
   procedure Test_Enclosures is
      use Optimization.Linalg;
      use type Spec.Real;

      --  Now and then, a product is too small for all or any of its digits.
      function Any return Finite_Float is
        ((Real - 0.5)
           * 10.0 ** (if Chance (10) then Int (-180, -140)
                      else Int (-20, 20)));

      E, Before : Enclosure;
      A, B      : Finite_Float;
      R, Q      : Radius;
      N         : constant := 5;
      M         : Matrix (1 .. N, 1 .. N);
      X         : Vector (1 .. N);
      C         : Coeff_Vector (1 .. N);
   begin
      for Number in 1 .. 60 loop
         E := Enclosure_Of (Any);
         for K in 1 .. 5 loop
            Before := E;
            A := Any;
            B := Any;
            Add_Product (E, A, B);
            Check (E.Valid, "a sum of products out of range");
            pragma Assert
              (Has_Added (E, Before, Spec.Exact (A) * Spec.Exact (B)));
         end loop;
         Check (E.Rad <= 1.0E-13 * 10.0 ** 41, "a radius without measure");
         Check (Lower_End (E) <= E.Mid - E.Rad, "a lower end that is higher");
         pragma Assert
           (Spec.Exact (Lower_End (E))
              <= Spec.Exact (E.Mid) - Spec.Exact (E.Rad));

         Before := E;
         R := abs Any;
         Q := abs Any;
         Widen (E, R, Q);
         pragma Assert
           (Spec.Exact (E.Rad)
              >= Spec.Exact (Before.Rad) + Spec.Exact (R) * Spec.Exact (Q));
         pragma Assert
           (Spec.Exact (Product_Down (R, Q))
              <= Spec.Exact (R) * Spec.Exact (Q));
         Check (Product_Down (R, Q) >= R * Q * (1.0 - 1.0E-14)
                or else R * Q <= 1.0E-280,
                "a product that is much too small");

         E := Enclosure_Of (1.0);
         Add_Scaled (E, A, Before);
         pragma Assert
           (abs (Spec.Exact (E.Mid) - 1.0
                   - Spec.Exact (A) * Spec.Exact (Before.Mid))
              + abs Spec.Exact (A) * Spec.Exact (Before.Rad)
            <= Spec.Exact (E.Rad));

         --  Sums of products of arrays
         for I in 1 .. N loop
            X (I) := Any;
            C (I) := (Real - 0.5) * 10.0 ** Int (-10, 10);
            for J in 1 .. N loop
               M (I, J) := (Real - 0.5) * 10.0 ** Int (-10, 10);
            end loop;
         end loop;
         E := Enclosure_Of (0.0);
         Add_Dot (E, Maximize, C, X);
         pragma Assert
           (Encloses
              (E, Spec.Dot (Spec.Oriented (Maximize, C), Spec.Exact (X), N)));
         E := Enclosure_Of (0.0);
         Add_Row_Product (E, M, 2, X);
         pragma Assert
           (Encloses (E, Spec.Row_Product (M, 2, Spec.Exact (X), N)));
         E := Enclosure_Of (0.0);
         Subtract_Column_Product (E, M, 3, Minimize, X);
         pragma Assert
           (Encloses
              (E,
               0.0 - Spec.Column_Product
                       (M, 3, Spec.Oriented (Minimize, X), N)));
      end loop;
   end Test_Enclosures;

   --  Nothing is known about a value that may have left the range. Each of
   --  these goes past one limit only.
   procedure Test_Range is
      use Optimization.Linalg;

      Last : constant Finite_Float := Finite_Float'Last;
      E    : Enclosure;
      Sign : Finite_Float := 1.0;

      --  Is E + A * B in range?
      function Has_Sum
        (Mid : Finite_Float; Rad : Radius; A, B : Finite_Float) return Boolean
      is
         Next : Enclosure := (Mid, Rad, Valid => True);
      begin
         Add_Product (Next, A, B);
         return Next.Valid;
      end Has_Sum;

      --  Is a radius that grows by A * B?
      function Has_Radius (Rad, A, B : Radius) return Boolean is
         Next : Enclosure := (1.0, Rad, Valid => True);
      begin
         Widen (Next, A, B);
         return Next.Valid;
      end Has_Radius;
   begin
      for Number in 1 .. 2 loop
         Check (Has_Sum (0.4 * Sign * Last, 0.0, 0.5 * Sign * Last, 1.0),
                "a large sum");
         Check (not Has_Sum (0.9 * Sign * Last, 0.0, 0.9 * Sign * Last, 1.0),
                "a sum beyond the range");
         Check (not Has_Sum (-Sign * Last, 0.0, 1.5E75 * Sign, 1.0E75),
                "a product beyond the range in a sum within it");
         Check (not Has_Sum (0.0, Last, Sign, 1.0),
                "a sum with a radius beyond the range");
         Sign := -1.0;
      end loop;

      Check (Has_Radius (0.4 * Last, 0.5 * Last, 1.0), "a large radius");
      Check (not Has_Radius (0.0, 1.0E100, 1.0E100),
             "a product beyond the range as a radius");
      Check (not Has_Radius (0.0, Last, 1.0),
             "a product that leaves the range when it is rounded up");
      Check (not Has_Radius (0.9 * Last, 0.9 * Last, 1.0),
             "a radius beyond the range");

      Check (Product_Down (1.0E100, 1.0E100) = Last,
             "the lower end of a product beyond the range");
      Check (Product_Down (1.0E-200, 1.0E-200) = 0.0,
             "the lower end of a product too small for a float");

      --  What is unknown stays so, and so does all that contains it.
      for Is_Known in Boolean loop
         E := (2.0, 1.0, Valid => Is_Known);
         Check (Opposite (E).Valid = Is_Known
                and then Surely_Nonnegative (E) = Is_Known, "its sign");
         Add_Product (E, 1.0, 1.0);
         Check (E.Valid = Is_Known, "a product more");
         Widen (E, 1.0, 1.0);
         Check (E.Valid = Is_Known, "a wider radius");
         for Is_Added_Known in Boolean loop
            E.Valid := Is_Known;
            Add_Scaled (E, 1.0, (2.0, 1.0, Valid => Is_Added_Known));
            Check (E.Valid = (Is_Known and then Is_Added_Known),
                   "another enclosure more");
         end loop;
      end loop;
      Check (not Surely_Nonnegative ((1.0, 2.0, Valid => False)),
             "the sign of an unknown value that could be negative");
   end Test_Range;

   procedure Try (Number : Positive) is
   begin
      Try_Planted (Number);
      Try_Planted_QP (Number);
      Try_Infeasible (Number);
      Try_Unbounded (Number);
   end Try;

   procedure Run is
   begin
      Seed (1);
      Test_Limits;
      Test_Sizes;
      Test_Quadratic_Form;
      Test_Nonconvex;
      Test_Enclosures;
      Test_Range;
      for Number in 1 .. (if Checks_Contracts then 20 else 5000) loop
         Try (Number);
      end loop;
      Report ("certificates");
   end Run;

end Certificate_Tests;
