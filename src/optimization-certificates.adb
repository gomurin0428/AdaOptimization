pragma Ada_2022;

with Optimization.Linalg;
with Optimization.Spec.Lemmas;

package body Optimization.Certificates
  with SPARK_Mode
is
   use Optimization.Linalg;
   use Optimization.Spec;

   --  A build with all contracts checked runs the postconditions of this
   --  body, but not the steps of the proofs that call lemmas: those
   --  subprograms turn their own assertions off.

   --  The size that a tolerance is relative to
   function Size (Value : Finite_Float) return Finite_Float is
     (Long_Float'Max (1.0, abs Value));

   -----------------
   -- Comparisons --
   -----------------

   --  Every value that E encloses is Within Tolerance of the bounds.
   function Surely_Within
     (E : Enclosure; Lower, Upper : Bound_Float; Tolerance : Tolerance_Value)
      return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Within'Result
        then E.Valid
          and then
            (if Has_Lower (Lower)
             then Exact (E.Mid) - Exact (E.Rad)
                    >= Lower_Limit (Lower, Exact (Tolerance)))
          and then
            (if Has_Upper (Upper)
             then Exact (E.Mid) + Exact (E.Rad)
                    <= Upper_Limit (Upper, Exact (Tolerance))))
   is
      D : Enclosure;
   begin
      if not E.Valid then
         return False;
      end if;
      if Has_Lower (Lower) then
         D := E;
         Add_Product (D, -1.0, Lower);
         Add_Product (D, Tolerance, Size (Lower));
         if not Surely_Nonnegative (D) then
            return False;
         end if;
      end if;
      if Has_Upper (Upper) then
         D := Opposite (E);
         Add_Product (D, 1.0, Upper);
         Add_Product (D, Tolerance, Size (Upper));
         if not Surely_Nonnegative (D) then
            return False;
         end if;
      end if;
      return True;
   end Surely_Within;

   --  Every value that E encloses is at most Tolerance from Claim, relative to
   --  the size of Claim.
   function Surely_Near
     (E : Enclosure; Claim : Finite_Float; Tolerance : Tolerance_Value)
      return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Near'Result
        then E.Valid
          and then abs (Exact (E.Mid) - Exact (Claim)) + Exact (E.Rad)
                     <= Relative (Tolerance, Claim))
   is
      D : Enclosure;
   begin
      if not E.Valid then
         return False;
      end if;
      D := E;
      Add_Product (D, -1.0, Claim);
      Add_Product (D, Tolerance, Size (Claim));
      if not Surely_Nonnegative (D) then
         return False;
      end if;
      D := Opposite (E);
      Add_Product (D, 1.0, Claim);
      Add_Product (D, Tolerance, Size (Claim));
      if not Surely_Nonnegative (D) then
         return False;
      end if;
      return True;
   end Surely_Near;

   ---------------------
   -- Verify_Feasible --
   ---------------------

   function Verify_Feasible
     (Model : Dense_Problem; X : Vector; Tolerance : Tolerance_Value := 1.0E-7)
      return Boolean
   is
      Point : constant Real_Vector := Exact (X) with Ghost;
      E     : Enclosure;
   begin
      for J in 1 .. Model.Num_Vars loop
         if not Surely_Within
                  (Enclosure_Of (X (J)), Model.Lower (J), Model.Upper (J),
                   Tolerance)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Within (Point (K), Model.Lower (K), Model.Upper (K),
                      Exact (Tolerance)));
      end loop;
      for I in 1 .. Model.Num_Rows loop
         E := Enclosure_Of (0.0);
         Add_Row_Product (E, Model.A, I, X);
         if not Surely_Within
                  (E, Model.Row_Min (I), Model.Row_Max (I), Tolerance)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              Within
                (Row_Product (Model.A, K, Point, Model.Num_Vars),
                 Model.Row_Min (K), Model.Row_Max (K), Exact (Tolerance)));
      end loop;
      return True;
   end Verify_Feasible;

   -----------------
   -- Dual bounds --
   -----------------

   function Larger (A, B : Radius) return Radius is
     (if A >= B then A else B)
   with
     Global => null,
     Post   => Exact (Larger'Result)
       = (if Exact (A) >= Exact (B) then Exact (A) else Exact (B));

   --  Some value that D encloses is above zero, or below it.

   function Can_Be_Positive (D : Enclosure) return Boolean is
     (-D.Mid < D.Rad)
   with
     Global => null,
     Post   => Can_Be_Positive'Result = (Exact (D.Mid) + Exact (D.Rad) > 0.0);

   function Can_Be_Negative (D : Enclosure) return Boolean is
     (D.Mid < D.Rad)
   with
     Global => null,
     Post   => Can_Be_Negative'Result = (Exact (D.Mid) - Exact (D.Rad) < 0.0);

   --  The size of the bounds that count for the values of D. The larger one
   --  may be far away, and would make much of a small radius.
   function Bound_Size (D : Enclosure; Lower, Upper : Bound_Float)
      return Radius
   is
     (Larger
        ((if Has_Lower (Lower) and then Can_Be_Positive (D)
          then Magnitude (Lower) else 0.0),
         (if Has_Upper (Upper) and then Can_Be_Negative (D)
          then Magnitude (Upper) else 0.0)))
   with Global => null;

   --  Total + Bound_Term (D), for every value of D that the enclosure holds:
   --  the term of its middle, and Lemma_Bound_Term_Lipschitz for the rest
   procedure Add_Bound_Term
     (Total : in out Enclosure; D : Enclosure; Lower, Upper : Bound_Float)
   with
     Global => null,
     Post   =>
       (if Total.Valid
        then Total'Old.Valid and then D.Valid
          and then
            abs (Exact (Total.Mid) - Exact (Total'Old.Mid)
                   - Bound_Term (Exact (D.Mid), Lower, Upper))
              + Exact (D.Rad) * Exact (Bound_Size (D, Lower, Upper))
            <= Exact (Total.Rad) - Exact (Total'Old.Rad))
   is
      Bound : constant Bound_Float :=
        (if D.Mid >= 0.0
         then (if Has_Lower (Lower) then Lower else 0.0)
         else (if Has_Upper (Upper) then Upper else 0.0));
   begin
      Add_Product (Total, D.Mid, Bound);
      Widen (Total, D.Rad, Bound_Size (D, Lower, Upper));
      Total.Valid := Total.Valid and then D.Valid;
   end Add_Bound_Term;

   function Give_Size (D : Enclosure; Lower, Upper : Bound_Float)
      return Radius
   is
     (Larger
        ((if Has_Lower (Lower) and then Can_Be_Positive (D)
          then Size (Lower) else 0.0),
         (if Has_Upper (Upper) and then Can_Be_Negative (D)
          then Size (Upper) else 0.0)))
   with Global => null;

   --  Total + Give (D), for every value of D that the enclosure holds
   --  (Lemma_Give_Lipschitz)
   procedure Add_Give
     (Total : in out Enclosure; D : Enclosure; Lower, Upper : Bound_Float)
   with
     Global => null,
     Post   =>
       (if Total.Valid
        then Total'Old.Valid and then D.Valid
          and then
            abs (Exact (Total.Mid) - Exact (Total'Old.Mid)
                   - Give (Exact (D.Mid), Lower, Upper))
              + Exact (D.Rad) * Exact (Give_Size (D, Lower, Upper))
            <= Exact (Total.Rad) - Exact (Total'Old.Rad))
   is
      Unit : constant Radius :=
        (if D.Mid >= 0.0
         then (if Has_Lower (Lower) then Size (Lower) else 0.0)
         else (if Has_Upper (Upper) then Size (Upper) else 0.0));
   begin
      Add_Product (Total, Magnitude (D.Mid), Unit);
      Widen (Total, D.Rad, Give_Size (D, Lower, Upper));
      Total.Valid := Total.Valid and then D.Valid;
   end Add_Give;

   --  No value of E is above Limit.
   function Surely_At_Most (E : Enclosure; Limit : Radius) return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_At_Most'Result
        then E.Valid
          and then Exact (E.Mid) + Exact (E.Rad) <= Exact (Limit))
   is
      D : Enclosure := Opposite (E);
   begin
      Add_Product (D, 1.0, Limit);
      return Surely_Nonnegative (D);
   end Surely_At_Most;

   --  No value of E is below Limit.
   function Surely_At_Least
     (E : Enclosure; Limit : Finite_Float) return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_At_Least'Result
        then E.Valid
          and then Exact (E.Mid) - Exact (E.Rad) >= Exact (Limit))
   is
      D : Enclosure := E;
   begin
      Add_Product (D, -1.0, Limit);
      return Surely_Nonnegative (D);
   end Surely_At_Least;

   --  Where a bound is absent, every value of D has the sign that needs no
   --  such bound, but for Tolerance.
   function Surely_Signed
     (D : Enclosure; Lower, Upper : Bound_Float; Tolerance : Radius)
      return Boolean
   is
     (D.Valid
      and then (Has_Lower (Lower) or else Surely_At_Most (D, Tolerance))
      and then
        (Has_Upper (Upper) or else Surely_At_Most (Opposite (D), Tolerance)))
   with Global => null;

   --  Tolerance times a size that what E encloses surely has
   function Allowance
     (E : Enclosure; Tolerance : Tolerance_Value) return Radius
   with
     Global => null,
     Post   => Allowance'Result = 0.0
       or else
         (E.Valid
          and then Exact (Allowance'Result)
                     <= Exact (Tolerance) * (Exact (E.Mid) - Exact (E.Rad)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Low : Long_Float;
   begin
      if not E.Valid then
         return 0.0;
      end if;
      Low := Lower_End (E);
      if Low not in Radius then
         return 0.0;
      end if;
      Lemmas.Lemma_Times_Monotonic
        (Exact (Low), Exact (E.Mid) - Exact (E.Rad), Exact (Tolerance));
      return Product_Down (Tolerance, Low);
   end Allowance;

   --  A size that every size which E encloses surely has
   function Least_Size (E : Enclosure) return Real is
     (if E.Valid and then Exact (E.Mid) >= Exact (E.Rad)
      then Exact (E.Mid) - Exact (E.Rad) else 0.0)
   with Ghost, Global => null;

   --  A size that the terms of the reduced cost of column J surely have if
   --  Own encloses that of the terms of its gradient
   function Sure_Size
     (Model : Dense_Problem;
      Sense : Objective_Sense;
      Y     : Vector;
      J     : Index;
      Own   : Enclosure) return Real
   is
     (Least_Size (Own)
      + Column_Size (Model.A, J, Oriented (Sense, Y), Model.Num_Rows))
   with
     Ghost,
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows
       and then J <= Model.Num_Vars;

   --  The reduced cost of column J, which D encloses, has a sign for which
   --  its variable needs no bound that it lacks, but for rounding errors.
   function Has_Sign
     (Model     : Dense_Problem;
      Sense     : Objective_Sense;
      Y         : Vector;
      J         : Index;
      D         : Enclosure;
      Own       : Enclosure;
      Tolerance : Tolerance_Value) return Boolean
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows
       and then J <= Model.Num_Vars,
     Post   =>
       (if Has_Sign'Result
        then D.Valid
          and then
            (if not Has_Lower (Model.Lower (J))
             then Exact (D.Mid) + Exact (D.Rad)
                    <= Exact (Tolerance) * Sure_Size (Model, Sense, Y, J, Own))
          and then
            (if not Has_Upper (Model.Upper (J))
             then Exact (D.Mid) - Exact (D.Rad)
                    >= 0.0 - Exact (Tolerance)
                               * Sure_Size (Model, Sense, Y, J, Own)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Terms : constant Real := Sure_Size (Model, Sense, Y, J, Own)
      with Ghost;
      E     : Enclosure :=
        (if Surely_Nonnegative (Own) then Own else Enclosure_Of (0.0));
   begin
      if Surely_Signed (D, Model.Lower (J), Model.Upper (J), 0.0) then
         return True;
      end if;
      Add_Column_Size (E, Model.A, J, Sense, Y);
      if E.Valid then
         Lemmas.Lemma_Times_Monotonic
           (Exact (E.Mid) - Exact (E.Rad), Terms, Exact (Tolerance));
      end if;
      return Surely_Signed
        (D, Model.Lower (J), Model.Upper (J), Allowance (E, Tolerance));
   end Has_Sign;

   --  The share of the rows in the bound that Y proves
   procedure Add_Rows
     (Total : in out Enclosure;
      Good  : out Boolean;
      Model : Dense_Problem;
      Sense : Objective_Sense;
      Y     : Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows,
     Post   =>
       Has_Added
         (Total, Total'Old,
          Rows_Bound (Model, Oriented (Sense, Y), Model.Num_Rows))
       and then
       (if Good
        then (for all I in 1 .. Model.Num_Rows =>
                Sign_Agrees
                  (Oriented (Sense, Y) (I),
                   Model.Row_Min (I), Model.Row_Max (I), 0.0)))
   is
      Prices : constant Real_Vector := Oriented (Sense, Y) with Ghost;
      V      : Finite_Float;
   begin
      Good := True;
      for I in 1 .. Model.Num_Rows loop
         V := Signed (Sense, Y (I));
         if (not Has_Lower (Model.Row_Min (I)) and then V > 0.0)
           or else (not Has_Upper (Model.Row_Max (I)) and then V < 0.0)
         then
            Good := False;
         end if;
         Add_Bound_Term
           (Total, Enclosure_Of (V), Model.Row_Min (I), Model.Row_Max (I));
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Rows_Bound (Model, Prices, I)));
         pragma Loop_Invariant
           (if Good
            then (for all K in 1 .. I =>
                    Sign_Agrees
                      (Prices (K), Model.Row_Min (K), Model.Row_Max (K),
                       0.0)));
      end loop;
   end Add_Rows;

   ---------------------
   -- Linear programs --
   ---------------------

   function LP_Reduced_Cost
     (Model : Dense_Problem; Y : Vector; J : Index) return Enclosure
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows
       and then J <= Model.Num_Vars,
     Post   => Encloses
       (LP_Reduced_Cost'Result,
        Reduced_Cost
          (Model, Min_Cost (Model), Oriented (Model.Sense, Y), J))
   is
      D : Enclosure := Enclosure_Of (Signed (Model.Sense, Model.Cost (J)));
   begin
      Subtract_Column_Product (D, Model.A, J, Model.Sense, Y);
      return D;
   end LP_Reduced_Cost;

   procedure Bound_LP
     (Model     : Dense_Problem;
      Y         : Vector;
      Tolerance : Tolerance_Value;
      Total     : out Enclosure;
      Good      : out Boolean)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows,
     Post   =>
       Encloses
         (Total,
          Dual_Value (Model, Min_Cost (Model), Oriented (Model.Sense, Y)))
       and then
       (if Good
        then Signs_Agree
               (Model, Min_Cost (Model), Sizes (Min_Cost (Model)),
                Oriented (Model.Sense, Y), Exact (Tolerance)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      C : constant Real_Vector := Min_Cost (Model) with Ghost;
      S : constant Real_Vector := Sizes (C) with Ghost;
      P : constant Real_Vector := Oriented (Model.Sense, Y) with Ghost;
      D, Own : Enclosure;
   begin
      Total := Enclosure_Of (0.0);
      Add_Rows (Total, Good, Model, Model.Sense, Y);
      for J in 1 .. Model.Num_Vars loop
         D := LP_Reduced_Cost (Model, Y, J);
         Own := Enclosure_Of (Magnitude (Model.Cost (J)));
         Good := Good
           and then Has_Sign (Model, Model.Sense, Y, J, D, Own, Tolerance);
         if Good then
            Lemmas.Lemma_Sign_Agrees
              (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
               Sure_Size (Model, Model.Sense, Y, J, Own),
               Terms_Size (Model, S, P, J), Exact (Tolerance),
               Model.Lower (J), Model.Upper (J));
         end if;
         Add_Bound_Term (Total, D, Model.Lower (J), Model.Upper (J));
         if D.Valid then
            Lemmas.Lemma_Bound_Term_Lipschitz
              (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
               Model.Lower (J), Model.Upper (J),
               Exact (Bound_Size (D, Model.Lower (J), Model.Upper (J))));
         end if;
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Columns_Bound (Model, C, P, J)));
         pragma Loop_Invariant
           (if Good
            then Good'Loop_Entry
              and then
              (for all K in 1 .. J =>
                 Sign_Agrees
                   (Reduced_Cost (Model, C, P, K),
                    Model.Lower (K), Model.Upper (K),
                    Exact (Tolerance) * Terms_Size (Model, S, P, K))));
      end loop;
   end Bound_LP;

   ----------------------------------------
   -- Verify_Row and Verify_Out_Of_Reach --
   ----------------------------------------

   --  No value of E is below Bound by more than Close_Give, if Terms encloses
   --  the size of its terms.
   function Surely_Reaches
     (E, Terms : Enclosure; Bound : Bound_Float; Tolerance : Tolerances)
      return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Reaches'Result
        then E.Valid
          and then Exact (E.Mid) - Exact (E.Rad)
                     >= Exact (Bound)
                          - Close_Give (Bound, Least_Size (Terms), Tolerance))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      D     : Enclosure := E;
      Sizes : Enclosure := Terms;
      Give  : Radius;
   begin
      Add_Product (Sizes, 1.0, Magnitude (Bound));
      Give := Allowance (Sizes, Tolerance.Rounding);
      if Sizes.Valid then
         Lemmas.Lemma_Times_Monotonic
           (Exact (Sizes.Mid) - Exact (Sizes.Rad),
            Least_Size (Terms) + abs Exact (Bound),
            Exact (Tolerance.Rounding));
      end if;
      Lemmas.Lemma_Times_Monotonic
        (0.0, Least_Size (Terms) + abs Exact (Bound),
         Exact (Tolerance.Rounding));
      pragma Assert
        (Exact (Give)
           <= Exact (Tolerance.Rounding)
                * (Least_Size (Terms) + abs Exact (Bound)));
      Add_Product (D, -1.0, Bound);
      Add_Product (D, 1.0, Tolerance.Primal);
      Add_Product (D, 1.0, Give);
      return Surely_Nonnegative (D);
   end Surely_Reaches;

   function Verify_Row
     (Model : Dense_Problem; X : Vector; I : Index; Tolerance : Tolerances)
      return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Low   : constant Bound_Float := Model.Row_Min (I);
      High  : constant Bound_Float := Model.Row_Max (I);
      Size  : constant Real :=
        Row_Size (Model.A, I, Exact (X), Model.Num_Vars) with Ghost;
      Value : Enclosure := Enclosure_Of (0.0);
      Terms : Enclosure := Enclosure_Of (0.0);
   begin
      Add_Row_Product (Value, Model.A, I, X);
      Add_Row_Size (Terms, Model.A, I, X);
      pragma Assert (Least_Size (Terms) <= Size);
      if Has_Lower (Low) then
         if not Surely_Reaches (Value, Terms, Low, Tolerance) then
            return False;
         end if;
         Lemmas.Lemma_Times_Monotonic
           (Least_Size (Terms) + abs Exact (Low), Size + abs Exact (Low),
            Exact (Tolerance.Rounding));
         pragma Assert
           (Row_Product (Model.A, I, Exact (X), Model.Num_Vars)
              >= Exact (Low) - Close_Give (Low, Size, Tolerance));
      end if;
      if Has_Upper (High) then
         if not Surely_Reaches (Opposite (Value), Terms, -High, Tolerance) then
            return False;
         end if;
         pragma Assert (Exact (-High) = 0.0 - Exact (High));
         Lemmas.Lemma_Times_Monotonic
           (Least_Size (Terms) + abs Exact (High), Size + abs Exact (High),
            Exact (Tolerance.Rounding));
         pragma Assert
           (Row_Product (Model.A, I, Exact (X), Model.Num_Vars)
              <= Exact (High) + Close_Give (High, Size, Tolerance));
      end if;
      return True;
   end Verify_Row;

   --  Is_Beyond, by at least half of the leeway that the largest point within
   --  the bounds of the variables has
   function Surely_Beyond
     (Model     : Dense_Problem;
      Sense     : Objective_Sense;
      I         : Index;
      Limit     : Bound_Float;
      Tolerance : Tolerances) return Boolean
   with
     Global => null,
     Pre    => I <= Model.Num_Rows,
     Post   =>
       (if Surely_Beyond'Result then Is_Beyond (Model, Sense, I, Limit))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Total : Enclosure := Enclosure_Of (0.0);
      Size  : Enclosure := Enclosure_Of (Magnitude (Limit));
      D     : Finite_Float;
   begin
      for J in 1 .. Model.Num_Vars loop
         D := Signed (Sense, Model.A (I, J));
         if (D > 0.0 and then not Has_Lower (Model.Lower (J)))
           or else (D < 0.0 and then not Has_Upper (Model.Upper (J)))
         then
            return False;
         end if;
         if D /= 0.0 then
            Add_Bound_Term
              (Total, Enclosure_Of (D), Model.Lower (J), Model.Upper (J));
            Add_Product
              (Size, Magnitude (D),
               Larger (Magnitude (Model.Lower (J)),
                       Magnitude (Model.Upper (J))));
         end if;
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Row_Reach (Model, Sense, I, J)));
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Sign_Agrees (Oriented (Sense, Model.A (I, K)),
                           Model.Lower (K), Model.Upper (K), 0.0));
      end loop;
      pragma Assert
        (Encloses (Total, Row_Reach (Model, Sense, I, Model.Num_Vars)));
      Add_Product (Total, -1.0, Signed (Sense, Limit));
      pragma Assert
        (Encloses
           (Total,
            Row_Reach (Model, Sense, I, Model.Num_Vars)
              - Oriented (Sense, Limit)));
      Lemmas.Lemma_Times_Monotonic
        (Exact (-0.5 * Tolerance.Rounding), 0.0, Exact (Magnitude (Size.Mid)));
      Add_Product (Total, -0.5, Tolerance.Primal);
      Add_Product (Total, -0.5 * Tolerance.Rounding, Magnitude (Size.Mid));
      pragma Assert
        (if Total.Valid
         then Exact (Total.Mid) - Exact (Total.Rad)
                <= Row_Reach (Model, Sense, I, Model.Num_Vars)
                     - Oriented (Sense, Limit));
      return Size.Valid and then Total.Valid and then Lower_End (Total) > 0.0;
   end Surely_Beyond;

   function Verify_Out_Of_Reach
     (Model : Dense_Problem; I : Index; Tolerance : Tolerances) return Boolean
   is
     ((Has_Upper (Model.Row_Max (I))
       and then
         Surely_Beyond (Model, Minimize, I, Model.Row_Max (I), Tolerance))
      or else
      (Has_Lower (Model.Row_Min (I))
       and then
         Surely_Beyond (Model, Maximize, I, Model.Row_Min (I), Tolerance)));

   -----------------------
   -- Verify_LP_Optimal --
   -----------------------

   function Objective_Of (Model : Dense_Problem; X : Vector)
      return Finite_Float
   is
      E : Enclosure := Enclosure_Of (0.0);
   begin
      Add_Dot (E, Model.Sense, Model.Cost, X);
      return Signed (Model.Sense, E.Mid);
   end Objective_Of;

   function Verify_Objective
     (Model     : Dense_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerance_Value) return Boolean
   is
      E : Enclosure := Enclosure_Of (0.0);
   begin
      Add_Dot (E, Model.Sense, Model.Cost, X);
      return Surely_Near (E, Signed (Model.Sense, Objective), Tolerance);
   end Verify_Objective;

   function Verify_Gap
     (Sense            : Objective_Sense;
      Objective, Bound : Finite_Float;
      Tolerance        : Tolerance_Value) return Boolean
   is
     (Surely_Near
        (Enclosure_Of (Signed (Sense, Bound)), Signed (Sense, Objective),
         Tolerance));

   function Verify_LP_Optimal
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
      Total : Enclosure;
      Good  : Boolean;
   begin
      if not Verify_Feasible (Model, Answer.X, Tolerance.Primal)
        or else
          not Verify_Objective
                (Model, Answer.X, Answer.Objective, Tolerance.Gap)
        or else
          not Verify_Gap
                (Model.Sense, Answer.Objective, Answer.Dual_Bound,
                 Tolerance.Gap)
      then
         return False;
      end if;
      Bound_LP (Model, Answer.Row_Dual, Tolerance.Rounding, Total, Good);
      return Good
        and then Surely_At_Least
                   (Total, Signed (Model.Sense, Answer.Dual_Bound));
   end Verify_LP_Optimal;

   procedure Get_Dual_Bound
     (Model     : Dense_Problem;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean)
   is
      Total : Enclosure;
      Low   : Long_Float;
   begin
      Bound := 0.0;
      Bound_LP (Model, Row_Dual, Tolerance, Total, Proved);
      Proved := Proved and then Total.Valid;
      if Proved then
         Low := Lower_End (Total);
         if abs Low > Finite_Float'Last then
            Proved := False;
         else
            Bound := Signed (Model.Sense, Low);
         end if;
      end if;
   end Get_Dual_Bound;

   -------------------
   -- Infeasibility --
   -------------------

   function Farkas_Reduced_Cost
     (Model : Dense_Problem; Y : Vector; J : Index) return Enclosure
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows
       and then J <= Model.Num_Vars,
     Post   => Encloses
       (Farkas_Reduced_Cost'Result,
        Reduced_Cost (Model, No_Cost (Model), Oriented (Minimize, Y), J))
   is
      D : Enclosure := Enclosure_Of (0.0);
   begin
      Subtract_Column_Product (D, Model.A, J, Minimize, Y);
      return D;
   end Farkas_Reduced_Cost;

   --  What the rows can give in the proof of infeasibility by Y
   procedure Add_Rows_Give
     (Total : in out Enclosure; Model : Dense_Problem; Y : Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = Model.Num_Rows,
     Post   => Has_Added
       (Total, Total'Old,
        Rows_Give (Model, Oriented (Minimize, Y), Model.Num_Rows))
   is
      Prices : constant Real_Vector := Oriented (Minimize, Y) with Ghost;
   begin
      for I in 1 .. Model.Num_Rows loop
         Add_Give
           (Total, Enclosure_Of (Y (I)), Model.Row_Min (I),
            Model.Row_Max (I));
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Rows_Give (Model, Prices, I)));
      end loop;
   end Add_Rows_Give;

   function Verify_Infeasible
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
     (Verify_Infeasible (Model, Answer.Farkas, Tolerance));

   function Verify_Infeasible
     (Model     : Dense_Problem;
      Farkas    : Vector;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Y     : Vector renames Farkas;
      C     : constant Real_Vector := No_Cost (Model) with Ghost;
      P     : constant Real_Vector := Oriented (Minimize, Y) with Ghost;
      Total : Enclosure := Enclosure_Of (0.0);
      Give  : Enclosure := Enclosure_Of (0.0);
      D     : Enclosure;
      Good  : Boolean;
   begin
      Add_Rows (Total, Good, Model, Minimize, Y);
      if not Good then
         return False;
      end if;
      Add_Rows_Give (Give, Model, Y);
      for J in 1 .. Model.Num_Vars loop
         D := Farkas_Reduced_Cost (Model, Y, J);
         if not Has_Sign
                  (Model, Minimize, Y, J, D, Enclosure_Of (0.0),
                  Tolerance.Rounding)
         then
            return False;
         end if;
         Lemmas.Lemma_Sign_Agrees
           (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
            Sure_Size (Model, Minimize, Y, J, Enclosure_Of (0.0)),
            Terms_Size (Model, C, P, J), Exact (Tolerance.Rounding),
            Model.Lower (J), Model.Upper (J));
         Add_Bound_Term (Total, D, Model.Lower (J), Model.Upper (J));
         Add_Give (Give, D, Model.Lower (J), Model.Upper (J));
         Lemmas.Lemma_Bound_Term_Lipschitz
           (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
            Model.Lower (J), Model.Upper (J),
            Exact (Bound_Size (D, Model.Lower (J), Model.Upper (J))));
         Lemmas.Lemma_Give_Lipschitz
           (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
            Model.Lower (J), Model.Upper (J),
            Exact (Give_Size (D, Model.Lower (J), Model.Upper (J))));
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Columns_Bound (Model, C, P, J)));
         pragma Loop_Invariant
           (Has_Added
              (Give, Give'Loop_Entry, Columns_Give (Model, C, P, J)));
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Sign_Agrees
                (Reduced_Cost (Model, C, P, K),
                 Model.Lower (K), Model.Upper (K),
                 Exact (Tolerance.Rounding) * Terms_Size (Model, C, P, K)));
      end loop;
      pragma Assert
        (Signs_Agree (Model, C, C, P, Exact (Tolerance.Rounding)));
      if Give.Valid then
         Lemmas.Lemma_Scaled_Distance
           (Exact (-Tolerance.Primal), Dual_Give (Model, C, P),
            Exact (Give.Mid), Exact (Give.Rad));
      end if;
      Add_Scaled (Total, -Tolerance.Primal, Give);
      pragma Assert
        (Encloses
           (Total,
            Dual_Value (Model, C, P)
              + Exact (-Tolerance.Primal) * Dual_Give (Model, C, P)));
      pragma Assert
        (Exact (-Tolerance.Primal) * Dual_Give (Model, C, P)
           = 0.0 - Exact (Tolerance.Primal) * Dual_Give (Model, C, P));
      pragma Assert
        (if Total.Valid and then Lower_End (Total) > 0.0
         then Dual_Value (Model, C, P)
                > Exact (Tolerance.Primal) * Dual_Give (Model, C, P));
      pragma Assert
        (Exact (Tolerance.Primal) * Dual_Give (Model, C, P)
           = Exact (Tolerance.Primal) * Contradiction_Give (Model, Y));
      return Total.Valid and then Lower_End (Total) > 0.0;
   end Verify_Infeasible;

   function Verify_Unbounded
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
     (Verify_Unbounded (Model, Answer.X, Answer.Ray, Tolerance));

   --  No value of E, a change of a row with these bounds, moves it towards
   --  one of them by more than Tolerance.
   function Surely_Still
     (E : Enclosure; Lower, Upper : Bound_Float; Tolerance : Radius)
      return Boolean
   is
     (E.Valid
      and then
        (not Has_Lower (Lower)
         or else Surely_At_Most (Opposite (E), Tolerance))
      and then (not Has_Upper (Upper) or else Surely_At_Most (E, Tolerance)))
   with
     Global => null,
     Post   =>
       (if Surely_Still'Result
        then E.Valid
          and then
            (if Has_Lower (Lower)
             then Exact (E.Mid) - Exact (E.Rad) >= 0.0 - Exact (Tolerance))
          and then
            (if Has_Upper (Upper)
             then Exact (E.Mid) + Exact (E.Rad) <= Exact (Tolerance)));

   --  Row I moves towards none of its bounds along Ray, but for rounding
   --  errors.
   function Row_Is_Still
     (Model     : Dense_Problem;
      Ray       : Vector;
      I         : Index;
      Tolerance : Tolerance_Value) return Boolean
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then I <= Model.Num_Rows,
     Post   =>
       (if Row_Is_Still'Result
        then Is_Still
               (Row_Product (Model.A, I, Exact (Ray), Model.Num_Vars),
                Model.Row_Min (I), Model.Row_Max (I),
                Exact (Tolerance)
                  * Row_Size (Model.A, I, Exact (Ray), Model.Num_Vars)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Change : constant Real :=
        Row_Product (Model.A, I, Exact (Ray), Model.Num_Vars) with Ghost;
      Size   : constant Real :=
        Row_Size (Model.A, I, Exact (Ray), Model.Num_Vars) with Ghost;
      E, Z   : Enclosure := Enclosure_Of (0.0);
      Most   : Radius;
   begin
      Add_Row_Product (E, Model.A, I, Ray);
      if Surely_Still (E, Model.Row_Min (I), Model.Row_Max (I), 0.0) then
         Lemmas.Lemma_Is_Still
           (Change, Exact (E.Mid), Exact (E.Rad), 0.0, Size, Exact (Tolerance),
            Model.Row_Min (I), Model.Row_Max (I));
         return True;
      end if;
      Add_Row_Size (Z, Model.A, I, Ray);
      Most := Allowance (Z, Tolerance);
      if not Surely_Still (E, Model.Row_Min (I), Model.Row_Max (I), Most) then
         return False;
      end if;
      Lemmas.Lemma_Is_Still
        (Change, Exact (E.Mid), Exact (E.Rad),
         (if Most = 0.0 then 0.0 else Exact (Z.Mid) - Exact (Z.Rad)), Size,
         Exact (Tolerance), Model.Row_Min (I), Model.Row_Max (I));
      return True;
   end Row_Is_Still;

   function Stays_Within
     (Model : Dense_Problem; Ray : Vector; Tolerance : Tolerance_Value)
      return Boolean
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   =>
       (if Stays_Within'Result
        then Stays_Inside (Model, Ray, Exact (Tolerance)))
   is
      R : constant Real_Vector := Exact (Ray) with Ghost;
   begin
      for J in 1 .. Model.Num_Vars loop
         if (Has_Lower (Model.Lower (J)) and then Ray (J) < 0.0)
           or else (Has_Upper (Model.Upper (J)) and then Ray (J) > 0.0)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              (if Has_Lower (Model.Lower (K)) then Ray (K) >= 0.0)
              and then (if Has_Upper (Model.Upper (K)) then Ray (K) <= 0.0));
      end loop;
      for I in 1 .. Model.Num_Rows loop
         if not Row_Is_Still (Model, Ray, I, Tolerance) then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              Is_Still
                (Row_Product (Model.A, K, R, Model.Num_Vars),
                 Model.Row_Min (K), Model.Row_Max (K),
                 Exact (Tolerance)
                   * Row_Size (Model.A, K, R, Model.Num_Vars)));
      end loop;
      return True;
   end Stays_Within;

   --  What E encloses is more than Tolerance times what Z does.
   function Surely_Exceeds
     (E, Z : Enclosure; Tolerance : Tolerance_Value) return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Exceeds'Result
        then E.Valid and then Z.Valid
          and then Exact (E.Mid) - Exact (E.Rad)
                     > Exact (Tolerance) * (Exact (Z.Mid) + Exact (Z.Rad)))
   is
      D : Enclosure := E;
   begin
      Add_Scaled (D, -Tolerance, Z);
      return D.Valid and then Lower_End (D) > 0.0;
   end Surely_Exceeds;

   function Verify_Unbounded
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Slope : Enclosure := Enclosure_Of (0.0);
      Size  : Enclosure := Enclosure_Of (0.0);
   begin
      if not Verify_Feasible (Model, X, Tolerance.Primal) then
         return False;
      end if;
      Add_Dot (Slope, Model.Sense, Model.Cost, Ray);
      Add_Dot_Size (Size, Model.Sense, Model.Cost, Ray);
      if not Surely_Exceeds (Opposite (Slope), Size, Tolerance.Rounding) then
         return False;
      end if;
      Lemmas.Lemma_Times_Monotonic
        (Dot (Sizes (Min_Cost (Model)), Sizes (Exact (Ray)), Model.Num_Vars),
         Exact (Size.Mid) + Exact (Size.Rad), Exact (Tolerance.Rounding));
      return Stays_Within (Model, Ray, Tolerance.Rounding);
   end Verify_Unbounded;

   ------------------------
   -- Quadratic programs --
   ------------------------

   --  X * Q * X
   procedure Get_Curvature
     (Model : Quadratic_Problem; X : Vector; Total : out Enclosure)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   => Encloses (Total, Curvature (Model, Exact (X)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      P : constant Real_Vector := Exact (X) with Ghost;
      E : Enclosure;
   begin
      Total := Enclosure_Of (0.0);
      for J in 1 .. Model.Num_Vars loop
         E := Enclosure_Of (0.0);
         Add_Row_Product (E, Model.Q, J, X);
         Add_Scaled (Total, X (J), E);
         pragma Loop_Invariant
           (Has_Added (Total, Total'Loop_Entry, Bilinear (Model.Q, P, P, J)));
      end loop;
   end Get_Curvature;

   --  0.5 * X * Q * X + Cost * X
   procedure Get_Value
     (Model : Quadratic_Problem; X : Vector; Value : out Enclosure)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   => Encloses (Value, Objective_Value (Model, Exact (X)))
   is
      Curved : Enclosure;
   begin
      Get_Curvature (Model, X, Curved);
      Value := Enclosure_Of (0.0);
      Add_Dot (Value, Minimize, Model.Linear.Cost, X);
      Add_Scaled (Value, 0.5, Curved);
   end Get_Value;

   function Objective_Of (Model : Quadratic_Problem; X : Vector)
      return Finite_Float
   is
      Value : Enclosure;
   begin
      Get_Value (Model, X, Value);
      return Value.Mid;
   end Objective_Of;

   function Verify_Objective
     (Model     : Quadratic_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerance_Value) return Boolean
   is
      Value : Enclosure;
   begin
      Get_Value (Model, X, Value);
      return Surely_Near (Value, Objective, Tolerance);
   end Verify_Objective;

   --  The reduced cost of column J for the gradient at X, and the size of the
   --  terms of its element of the gradient
   procedure Get_QP_Reduced_Cost
     (Model  : Quadratic_Problem;
      X, Y   : Vector;
      J      : Index;
      D, Own : out Enclosure)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Y'First = 1 and then Y'Last = Model.Num_Rows
       and then J <= Model.Num_Vars,
     Post   =>
       Encloses
         (D,
          Reduced_Cost
            (Model.Linear, Gradient (Model, Exact (X)),
             Oriented (Minimize, Y), J))
       and then Encloses (Own, Gradient_Size (Model, Exact (X)) (J))
   is
   begin
      D := Enclosure_Of (Model.Linear.Cost (J));
      Add_Row_Product (D, Model.Q, J, X);
      Subtract_Column_Product (D, Model.Linear.A, J, Minimize, Y);
      Own := Enclosure_Of (Magnitude (Model.Linear.Cost (J)));
      Add_Row_Size (Own, Model.Q, J, X);
   end Get_QP_Reduced_Cost;

   --  The Tangent_Bound of X and Y, for Curved = X * Q * X
   procedure Bound_QP
     (Model     : Quadratic_Problem;
      X, Y      : Vector;
      Curved    : Enclosure;
      Tolerance : Tolerance_Value;
      Total     : out Enclosure;
      Good      : out Boolean)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Y'First = 1 and then Y'Last = Model.Num_Rows
       and then Encloses (Curved, Curvature (Model, Exact (X))),
     Post   =>
       Encloses
         (Total, Tangent_Bound (Model, Exact (X), Oriented (Minimize, Y)))
       and then
       (if Good
        then Signs_Agree
               (Model.Linear, Gradient (Model, Exact (X)),
                Gradient_Size (Model, Exact (X)), Oriented (Minimize, Y),
                Exact (Tolerance)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      G : constant Real_Vector := Gradient (Model, Exact (X)) with Ghost;
      S : constant Real_Vector := Gradient_Size (Model, Exact (X)) with Ghost;
      P : constant Real_Vector := Oriented (Minimize, Y) with Ghost;
      D, Own : Enclosure;
   begin
      Total := Enclosure_Of (0.0);
      Add_Rows (Total, Good, Model.Linear, Minimize, Y);
      for J in 1 .. Model.Num_Vars loop
         Get_QP_Reduced_Cost (Model, X, Y, J, D, Own);
         Good := Good
           and then Has_Sign (Model.Linear, Minimize, Y, J, D, Own, Tolerance);
         if Good then
            Lemmas.Lemma_Sign_Agrees
              (Reduced_Cost (Model.Linear, G, P, J),
               Exact (D.Mid), Exact (D.Rad),
               Sure_Size (Model.Linear, Minimize, Y, J, Own),
               Terms_Size (Model.Linear, S, P, J), Exact (Tolerance),
               Model.Linear.Lower (J), Model.Linear.Upper (J));
         end if;
         Add_Bound_Term
           (Total, D, Model.Linear.Lower (J), Model.Linear.Upper (J));
         if D.Valid then
            Lemmas.Lemma_Bound_Term_Lipschitz
              (Reduced_Cost (Model.Linear, G, P, J),
               Exact (D.Mid), Exact (D.Rad),
               Model.Linear.Lower (J), Model.Linear.Upper (J),
               Exact (Bound_Size
                        (D, Model.Linear.Lower (J), Model.Linear.Upper (J))));
         end if;
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry,
               Columns_Bound (Model.Linear, G, P, J)));
         pragma Loop_Invariant
           (if Good
            then Good'Loop_Entry
              and then
              (for all K in 1 .. J =>
                 Sign_Agrees
                   (Reduced_Cost (Model.Linear, G, P, K),
                    Model.Linear.Lower (K), Model.Linear.Upper (K),
                    Exact (Tolerance) * Terms_Size (Model.Linear, S, P, K))));
      end loop;
      Add_Scaled (Total, -0.5, Curved);
      if Curved.Valid then
         Lemmas.Lemma_Scaled_Distance
           (Exact (-0.5), Curvature (Model, Exact (X)),
            Exact (Curved.Mid), Exact (Curved.Rad));
      end if;
      pragma Assert (Exact (-0.5) = 0.0 - 0.5);
      pragma Assert
        (Encloses
           (Total,
            Dual_Value (Model.Linear, G, P)
              - 0.5 * Curvature (Model, Exact (X))));
   end Bound_QP;

   function Verify_QP_Optimal
     (Model     : Quadratic_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
      Curved : Enclosure;
      Total  : Enclosure;
      Good   : Boolean;
   begin
      if Model.Linear.Sense /= Minimize or else not Is_Symmetric (Model.Q)
        or else
          not Verify_Feasible (Model.Linear, Answer.X, Tolerance.Primal)
        or else
          not Verify_Objective
                (Model, Answer.X, Answer.Objective, Tolerance.Gap)
        or else
          not Verify_Gap
                (Minimize, Answer.Objective, Answer.Dual_Bound, Tolerance.Gap)
      then
         return False;
      end if;
      Get_Curvature (Model, Answer.X, Curved);
      Bound_QP
        (Model, Answer.X, Answer.Row_Dual, Curved, Tolerance.Rounding,
         Total, Good);
      return Good and then Surely_At_Least (Total, Answer.Dual_Bound);
   end Verify_QP_Optimal;

   --  The slope of the objective at X along Ray
   procedure Get_Slope
     (Model : Quadratic_Problem; X, Ray : Vector; Slope : out Enclosure)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   => Encloses (Slope, 0.0 - Descent (Model, X, Ray))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      G : constant Real_Vector := Gradient (Model, Exact (X)) with Ghost;
      R : constant Real_Vector := Exact (Ray) with Ghost;
      E : Enclosure;
   begin
      Slope := Enclosure_Of (0.0);
      for J in 1 .. Model.Num_Vars loop
         E := Enclosure_Of (Model.Linear.Cost (J));
         Add_Row_Product (E, Model.Q, J, X);
         Add_Scaled (Slope, Ray (J), E);
         if E.Valid then
            Lemmas.Lemma_Scaled_Distance
              (R (J), G (J), Exact (E.Mid), Exact (E.Rad));
         end if;
         pragma Loop_Invariant
           (Has_Added (Slope, Slope'Loop_Entry, Dot (G, R, J)));
      end loop;
   end Get_Slope;

   --  The sizes of the terms of that slope, added up
   procedure Get_Slope_Size
     (Model : Quadratic_Problem; X, Ray : Vector; Size : out Enclosure)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   => Encloses
       (Size,
        Dot (Gradient_Size (Model, Exact (X)), Sizes (Exact (Ray)),
             Model.Num_Vars))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      G : constant Real_Vector := Gradient_Size (Model, Exact (X)) with Ghost;
      R : constant Real_Vector := Sizes (Exact (Ray)) with Ghost;
      E : Enclosure;
   begin
      Size := Enclosure_Of (0.0);
      for J in 1 .. Model.Num_Vars loop
         E := Enclosure_Of (Magnitude (Model.Linear.Cost (J)));
         Add_Row_Size (E, Model.Q, J, X);
         Add_Scaled (Size, Magnitude (Ray (J)), E);
         if E.Valid then
            Lemmas.Lemma_Scaled_Distance
              (R (J), G (J), Exact (E.Mid), Exact (E.Rad));
         end if;
         pragma Loop_Invariant
           (Has_Added (Size, Size'Loop_Entry, Dot (G, R, J)));
      end loop;
   end Get_Slope_Size;

   --  The sizes of the terms of the curvature along Ray, added up
   procedure Get_Curvature_Size
     (Model : Quadratic_Problem; Ray : Vector; Size : out Enclosure)
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   => Encloses
       (Size,
        Bilinear_Size (Model.Q, Exact (Ray), Exact (Ray), Model.Num_Vars))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      R : constant Real_Vector := Exact (Ray) with Ghost;
      E : Enclosure;
   begin
      Size := Enclosure_Of (0.0);
      for J in 1 .. Model.Num_Vars loop
         E := Enclosure_Of (0.0);
         Add_Row_Size (E, Model.Q, J, Ray);
         Add_Scaled (Size, Magnitude (Ray (J)), E);
         if E.Valid then
            Lemmas.Lemma_Scaled_Distance
              (Exact (Magnitude (Ray (J))),
               Row_Size (Model.Q, J, R, Model.Num_Vars),
               Exact (E.Mid), Exact (E.Rad));
         end if;
         pragma Assert
           (Bilinear_Size (Model.Q, R, R, J)
              = Bilinear_Size (Model.Q, R, R, J - 1)
                  + Exact (Magnitude (Ray (J)))
                      * Row_Size (Model.Q, J, R, Model.Num_Vars));
         pragma Loop_Invariant
           (Has_Added
              (Size, Size'Loop_Entry, Bilinear_Size (Model.Q, R, R, J)));
      end loop;
   end Get_Curvature_Size;

   function Verify_Unbounded
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Slope, Curved, Size : Enclosure;
   begin
      if Model.Linear.Sense /= Minimize or else not Is_Symmetric (Model.Q)
        or else not Verify_Feasible (Model.Linear, X, Tolerance.Primal)
      then
         return False;
      end if;
      Get_Slope (Model, X, Ray, Slope);
      Get_Slope_Size (Model, X, Ray, Size);
      if not Surely_Exceeds (Opposite (Slope), Size, Tolerance.Rounding)
        or else not Stays_Within (Model.Linear, Ray, Tolerance.Rounding)
      then
         return False;
      end if;
      Lemmas.Lemma_Times_Monotonic
        (Dot (Gradient_Size (Model, Exact (X)), Sizes (Exact (Ray)),
              Model.Num_Vars),
         Exact (Size.Mid) + Exact (Size.Rad), Exact (Tolerance.Rounding));
      Get_Curvature (Model, Ray, Curved);
      Get_Curvature_Size (Model, Ray, Size);
      Curved := Opposite (Curved);
      Add_Scaled (Curved, Tolerance.Rounding, Size);
      if Size.Valid then
         Lemmas.Lemma_Scaled_Distance
           (Exact (Tolerance.Rounding),
            Bilinear_Size (Model.Q, Exact (Ray), Exact (Ray), Model.Num_Vars),
            Exact (Size.Mid), Exact (Size.Rad));
      end if;
      return Surely_Nonnegative (Curved);
   end Verify_Unbounded;

   function Verify_Nonconvex
     (Model : Quadratic_Problem; Ray : Vector) return Boolean
   is
      E : Enclosure;
   begin
      Get_Curvature (Model, Ray, E);
      return E.Valid and then Lower_End (Opposite (E)) > 0.0;
   end Verify_Nonconvex;

   procedure Get_Dual_Bound
     (Model     : Quadratic_Problem;
      X         : Vector;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean)
   is
      Curved : Enclosure;
      Total  : Enclosure;
      Low    : Long_Float;
   begin
      Bound := 0.0;
      Get_Curvature (Model, X, Curved);
      Bound_QP (Model, X, Row_Dual, Curved, Tolerance, Total, Proved);
      Proved := Proved and then Total.Valid;
      if Proved then
         Low := Lower_End (Total);
         if abs Low > Finite_Float'Last then
            Proved := False;
         else
            Bound := Low;
         end if;
      end if;
   end Get_Dual_Bound;

   -------------
   -- Certify --
   -------------

   --  A multiplier whose sign only an absent bound would allow is noise of
   --  the solver, which would spoil the proof.
   procedure Drop_Noise
     (Model    : Dense_Problem;
      Sense    : Objective_Sense;
      Row_Dual : in out Vector)
   with
     Global => null,
     Pre    => Row_Dual'First = 1 and then Row_Dual'Last = Model.Num_Rows
   is
      V : Finite_Float;
   begin
      for I in Row_Dual'Range loop
         V := Signed (Sense, Row_Dual (I));
         if (not Has_Lower (Model.Row_Min (I)) and then V > 0.0)
           or else (not Has_Upper (Model.Row_Max (I)) and then V < 0.0)
         then
            Row_Dual (I) := 0.0;
         end if;
      end loop;
   end Drop_Noise;

   procedure Certify
     (Model     : Dense_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances := Default_Tolerances)
   is
      Proved : Boolean;
   begin
      Answer.Objective := Objective_Of (Model, Answer.X);
      Drop_Noise (Model, Model.Sense, Answer.Row_Dual);
      Get_Dual_Bound
        (Model, Answer.Row_Dual, Tolerance.Rounding, Answer.Dual_Bound,
         Proved);
      Answer.Status := Optimal_Verified;
      if not Proved
        or else not Verify_LP_Optimal (Model, Answer, Tolerance)
      then
         Answer.Status := Numerical_Difficulties;
      end if;
   end Certify;

   procedure Certify
     (Model     : Quadratic_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances := Default_Tolerances)
   is
      Proved : Boolean;
   begin
      Answer.Objective := Objective_Of (Model, Answer.X);
      Drop_Noise (Model.Linear, Minimize, Answer.Row_Dual);
      Get_Dual_Bound
        (Model, Answer.X, Answer.Row_Dual, Tolerance.Rounding,
         Answer.Dual_Bound, Proved);
      Answer.Status := Optimal_Verified;
      if not Proved
        or else not Verify_QP_Optimal (Model, Answer, Tolerance)
      then
         Answer.Status := Numerical_Difficulties;
      end if;
   end Certify;

end Optimization.Certificates;
