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

   ------------------
   -- Comparisons --
   ------------------

   --  Every value that E encloses is Within Slack of the bounds.
   function Surely_Within
     (E : Enclosure; Lower, Upper : Bound_Float; Slack : Tolerance)
      return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Within'Result
        then E.Valid
          and then
            (if Has_Lower (Lower)
             then Exact (E.Mid) - Exact (E.Rad)
                    >= Lower_Limit (Lower, Exact (Slack)))
          and then
            (if Has_Upper (Upper)
             then Exact (E.Mid) + Exact (E.Rad)
                    <= Upper_Limit (Upper, Exact (Slack))))
   is
      D : Enclosure;
   begin
      if not E.Valid then
         return False;
      end if;
      if Has_Lower (Lower) then
         D := E;
         Add_Product (D, -1.0, Lower);
         Add_Product (D, Slack, Size (Lower));
         if not Surely_Nonnegative (D) then
            return False;
         end if;
      end if;
      if Has_Upper (Upper) then
         D := Opposite (E);
         Add_Product (D, 1.0, Upper);
         Add_Product (D, Slack, Size (Upper));
         if not Surely_Nonnegative (D) then
            return False;
         end if;
      end if;
      return True;
   end Surely_Within;

   --  Every value that E encloses is at most Slack from Claim, relative to
   --  the size of Claim.
   function Surely_Near
     (E : Enclosure; Claim : Finite_Float; Slack : Tolerance) return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Near'Result
        then E.Valid
          and then abs (Exact (E.Mid) - Exact (Claim)) + Exact (E.Rad)
                     <= Relative (Slack, Claim))
   is
      D : Enclosure;
   begin
      if not E.Valid then
         return False;
      end if;
      D := E;
      Add_Product (D, -1.0, Claim);
      Add_Product (D, Slack, Size (Claim));
      if not Surely_Nonnegative (D) then
         return False;
      end if;
      pragma Assert
        (Exact (Claim) - Exact (E.Mid) + Exact (E.Rad)
           <= Relative (Slack, Claim));
      D := Opposite (E);
      Add_Product (D, 1.0, Claim);
      Add_Product (D, Slack, Size (Claim));
      if not Surely_Nonnegative (D) then
         return False;
      end if;
      pragma Assert
        (Exact (E.Mid) - Exact (Claim) + Exact (E.Rad)
           <= Relative (Slack, Claim));
      return True;
   end Surely_Near;

   --  Objective - Bound <= Relative (Slack, Objective), both for
   --  minimization
   function Surely_Closed
     (Objective, Bound : Finite_Float; Slack : Tolerance) return Boolean
   with
     Global => null,
     Post   =>
       (if Surely_Closed'Result
        then Exact (Objective) - Exact (Bound)
               <= Relative (Slack, Objective))
   is
      D : Enclosure := Enclosure_Of (Bound);
   begin
      Add_Product (D, -1.0, Objective);
      Add_Product (D, Slack, Size (Objective));
      return Surely_Nonnegative (D);
   end Surely_Closed;

   ---------------------
   -- Verify_Feasible --
   ---------------------

   function Verify_Feasible
     (Model : Dense_Problem; X : Vector; Slack : Tolerance := 1.0E-7)
      return Boolean
   is
      Point : constant Real_Vector := Exact (X) with Ghost;
      E     : Enclosure;
   begin
      for J in 1 .. Model.Num_Vars loop
         if not Surely_Within
                  (Enclosure_Of (X (J)), Model.Lower (J), Model.Upper (J),
                   Slack)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Within (Point (K), Model.Lower (K), Model.Upper (K),
                      Exact (Slack)));
      end loop;
      for I in 1 .. Model.Num_Rows loop
         E := Enclosure_Of (0.0);
         Add_Row_Product (E, Model.A, I, X);
         if not Surely_Within
                  (E, Model.Row_Min (I), Model.Row_Max (I), Slack)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              Within (Row_Product (Model.A, K, Point, Model.Num_Vars),
                      Model.Row_Min (K), Model.Row_Max (K), Exact (Slack)));
      end loop;
      return True;
   end Verify_Feasible;

   ------------------
   -- Dual bounds --
   ------------------

   function Larger (A, B : Radius) return Radius is
     (if A >= B then A else B)
   with
     Global => null,
     Post   => Exact (Larger'Result)
       = (if Exact (A) >= Exact (B) then Exact (A) else Exact (B));

   function Bound_Size (Lower, Upper : Bound_Float) return Radius is
     (Larger
        ((if Has_Lower (Lower) then Magnitude (Lower) else 0.0),
         (if Has_Upper (Upper) then Magnitude (Upper) else 0.0)))
   with
     Global => null,
     Post   =>
       (if Has_Lower (Lower)
        then abs Exact (Lower) <= Exact (Bound_Size'Result))
       and then
       (if Has_Upper (Upper)
        then abs Exact (Upper) <= Exact (Bound_Size'Result));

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
              + Exact (D.Rad) * Exact (Bound_Size (Lower, Upper))
            <= Exact (Total.Rad) - Exact (Total'Old.Rad))
   is
      Bound : constant Bound_Float :=
        (if D.Mid >= 0.0
         then (if Has_Lower (Lower) then Lower else 0.0)
         else (if Has_Upper (Upper) then Upper else 0.0));
   begin
      Add_Product (Total, D.Mid, Bound);
      Widen (Total, D.Rad, Bound_Size (Lower, Upper));
      Total.Valid := Total.Valid and then D.Valid;
   end Add_Bound_Term;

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
   --  such bound, but for Slack.
   function Surely_Signed
     (D : Enclosure; Lower, Upper : Bound_Float; Slack : Radius)
      return Boolean
   is
     (D.Valid
      and then (Has_Lower (Lower) or else Surely_At_Most (D, Slack))
      and then
        (Has_Upper (Upper) or else Surely_At_Most (Opposite (D), Slack)))
   with
     Global => null,
     Post   =>
       (if Surely_Signed'Result
        then D.Valid
          and then
            (if not Has_Lower (Lower)
             then Exact (D.Mid) + Exact (D.Rad) <= Exact (Slack))
          and then
            (if not Has_Upper (Upper)
             then Exact (D.Mid) - Exact (D.Rad) >= 0.0 - Exact (Slack)));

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
                (if not Has_Lower (Model.Row_Min (I))
                 then Oriented (Sense, Y) (I) <= 0.0)
                and then
                (if not Has_Upper (Model.Row_Max (I))
                 then Oriented (Sense, Y) (I) >= 0.0)))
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
                    (if not Has_Lower (Model.Row_Min (K))
                     then Prices (K) <= 0.0)
                    and then
                    (if not Has_Upper (Model.Row_Max (K))
                     then Prices (K) >= 0.0)));
      end loop;
   end Add_Rows;

   ----------------------
   -- Linear programs --
   ----------------------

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
     (Model : Dense_Problem;
      Y     : Vector;
      Slack : Tolerance;
      Total : out Enclosure;
      Good  : out Boolean)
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
               (Model, Min_Cost (Model), Oriented (Model.Sense, Y),
                Exact (Slack)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      C     : constant Real_Vector := Min_Cost (Model) with Ghost;
      P     : constant Real_Vector := Oriented (Model.Sense, Y) with Ghost;
      D     : Enclosure;
      Limit : Radius;
   begin
      Total := Enclosure_Of (0.0);
      Add_Rows (Total, Good, Model, Model.Sense, Y);
      for J in 1 .. Model.Num_Vars loop
         D := LP_Reduced_Cost (Model, Y, J);
         Limit := Product_Down
           (Slack, Larger (1.0, Magnitude (Model.Cost (J))));
         pragma Assert
           (Exact (Limit) <= Exact (Slack) * Scale_Of (C (J)));
         Good := Good
           and then Surely_Signed (D, Model.Lower (J), Model.Upper (J), Limit);
         Add_Bound_Term (Total, D, Model.Lower (J), Model.Upper (J));
         if D.Valid then
            Lemmas.Lemma_Bound_Term_Lipschitz
              (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
               Model.Lower (J), Model.Upper (J),
               Exact (Bound_Size (Model.Lower (J), Model.Upper (J))));
         end if;
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Columns_Bound (Model, C, P, J)));
         pragma Loop_Invariant
           (if Good
            then Good'Loop_Entry
              and then
              (for all K in 1 .. J =>
                 (if not Has_Lower (Model.Lower (K))
                  then Reduced_Cost (Model, C, P, K)
                         <= Exact (Slack) * Scale_Of (C (K)))
                 and then
                 (if not Has_Upper (Model.Upper (K))
                  then Reduced_Cost (Model, C, P, K)
                         >= 0.0 - Exact (Slack) * Scale_Of (C (K)))));
      end loop;
   end Bound_LP;

   ------------------------
   -- Verify_LP_Optimal --
   ------------------------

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
      Slack     : Tolerance) return Boolean
   is
      E : Enclosure := Enclosure_Of (0.0);
   begin
      Add_Dot (E, Model.Sense, Model.Cost, X);
      return Surely_Near (E, Signed (Model.Sense, Objective), Slack);
   end Verify_Objective;

   function Verify_Gap
     (Sense            : Objective_Sense;
      Objective, Bound : Finite_Float;
      Slack            : Tolerance) return Boolean
   is
     (Surely_Closed (Signed (Sense, Objective), Signed (Sense, Bound), Slack));

   function Verify_LP_Optimal
     (Model  : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances := Default_Tolerances) return Boolean
   is
      Total : Enclosure;
      Good  : Boolean;
   begin
      if not Verify_Feasible (Model, Answer.X, Slack.Primal)
        or else
          not Verify_Objective (Model, Answer.X, Answer.Objective, Slack.Gap)
        or else
          not Verify_Gap
                (Model.Sense, Answer.Objective, Answer.Dual_Bound, Slack.Gap)
      then
         return False;
      end if;
      Bound_LP (Model, Answer.Row_Dual, Slack.Dual, Total, Good);
      return Good
        and then Surely_At_Least
                   (Total, Signed (Model.Sense, Answer.Dual_Bound));
   end Verify_LP_Optimal;

   procedure Get_Dual_Bound
     (Model    : Dense_Problem;
      Row_Dual : Vector;
      Slack    : Tolerance;
      Bound    : out Finite_Float;
      Proved   : out Boolean)
   is
      Total : Enclosure;
      Low   : Long_Float;
   begin
      Bound := 0.0;
      Bound_LP (Model, Row_Dual, Slack, Total, Proved);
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

   --------------------
   -- Infeasibility --
   --------------------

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

   function Verify_Infeasible
     (Model  : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances := Default_Tolerances) return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Y      : Vector renames Answer.Farkas;
      C      : constant Real_Vector := No_Cost (Model) with Ghost;
      P      : constant Real_Vector := Oriented (Minimize, Y) with Ghost;
      Total  : Enclosure := Enclosure_Of (0.0);
      D      : Enclosure;
      Good   : Boolean;
      Margin : Long_Float;
      Limit  : Radius;
   begin
      Add_Rows (Total, Good, Model, Minimize, Y);
      if not Good then
         return False;
      end if;
      for J in 1 .. Model.Num_Vars loop
         D := Farkas_Reduced_Cost (Model, Y, J);
         Add_Bound_Term (Total, D, Model.Lower (J), Model.Upper (J));
         if D.Valid then
            Lemmas.Lemma_Bound_Term_Lipschitz
              (Reduced_Cost (Model, C, P, J), Exact (D.Mid), Exact (D.Rad),
               Model.Lower (J), Model.Upper (J),
               Exact (Bound_Size (Model.Lower (J), Model.Upper (J))));
         end if;
         pragma Loop_Invariant
           (Has_Added
              (Total, Total'Loop_Entry, Columns_Bound (Model, C, P, J)));
      end loop;
      if not Total.Valid then
         return False;
      end if;
      Margin := Lower_End (Total);
      if Margin <= 0.0 or else Margin > Finite_Float'Last then
         return False;
      end if;
      pragma Assert (Dual_Value (Model, C, P) >= Exact (Margin));
      Limit := Product_Down (Slack.Dual, Margin);
      Lemmas.Lemma_Times_Monotonic
        (Exact (Margin), Dual_Value (Model, C, P), Exact (Slack.Dual));
      pragma Assert
        (Exact (Limit) <= Exact (Slack.Dual) * Dual_Value (Model, C, P));
      for J in 1 .. Model.Num_Vars loop
         D := Farkas_Reduced_Cost (Model, Y, J);
         if not Surely_Signed (D, Model.Lower (J), Model.Upper (J), Limit)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              (if not Has_Lower (Model.Lower (K))
               then Reduced_Cost (Model, C, P, K) <= Exact (Limit))
              and then
              (if not Has_Upper (Model.Upper (K))
               then Reduced_Cost (Model, C, P, K) >= 0.0 - Exact (Limit)));
      end loop;
      pragma Assert
        (for all J in 1 .. Model.Num_Vars => Scale_Of (C (J)) = 1.0);
      pragma Assert (Signs_Agree (Model, C, P, Exact (Limit)));
      pragma Assert
        (Signs_Agree
           (Model, C, P, Exact (Slack.Dual) * Dual_Value (Model, C, P)));
      return True;
   end Verify_Infeasible;

   function Verify_Unbounded
     (Model  : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances := Default_Tolerances) return Boolean
   is
     (Verify_Unbounded (Model, Answer.X, Answer.Ray, Slack));

   function Stays_Within
     (Model : Dense_Problem; Ray : Vector; Limit : Radius) return Boolean
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   =>
       (if Stays_Within'Result
        then Stays_Inside (Model, Ray, Exact (Limit)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      R : constant Real_Vector := Exact (Ray) with Ghost;
      E : Enclosure;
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
         E := Enclosure_Of (0.0);
         Add_Row_Product (E, Model.A, I, Ray);
         if not E.Valid
           or else (Has_Lower (Model.Row_Min (I))
                    and then not Surely_At_Most (Opposite (E), Limit))
           or else (Has_Upper (Model.Row_Max (I))
                    and then not Surely_At_Most (E, Limit))
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              (if Has_Lower (Model.Row_Min (K))
               then Row_Product (Model.A, K, R, Model.Num_Vars)
                      >= 0.0 - Exact (Limit))
              and then
              (if Has_Upper (Model.Row_Max (K))
               then Row_Product (Model.A, K, R, Model.Num_Vars)
                      <= Exact (Limit)));
      end loop;
      return True;
   end Stays_Within;

   function Verify_Unbounded
     (Model  : Dense_Problem;
      X, Ray : Vector;
      Slack  : Tolerances := Default_Tolerances) return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      E     : Enclosure := Enclosure_Of (0.0);
      Rate  : Long_Float;
      Limit : Radius;
   begin
      if not Verify_Feasible (Model, X, Slack.Primal) then
         return False;
      end if;
      Add_Dot (E, Model.Sense, Model.Cost, Ray);
      if not E.Valid then
         return False;
      end if;
      Rate := Lower_End (Opposite (E));
      if Rate <= 0.0 or else Rate > Finite_Float'Last then
         return False;
      end if;
      pragma Assert (Descent (Model, Ray) >= Exact (Rate));
      Limit := Product_Down (Slack.Dual, Rate);
      Lemmas.Lemma_Times_Monotonic
        (Exact (Rate), Descent (Model, Ray), Exact (Slack.Dual));
      pragma Assert
        (Exact (Limit) <= Exact (Slack.Dual) * Descent (Model, Ray));
      return Stays_Within (Model, Ray, Limit);
   end Verify_Unbounded;

   -------------------------
   -- Quadratic programs --
   -------------------------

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
         if E.Valid then
            Lemmas.Lemma_Scaled_Distance
              (P (J), Row_Product (Model.Q, J, P, Model.Num_Vars),
               Exact (E.Mid), Exact (E.Rad));
         end if;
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
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Curved : Enclosure;
   begin
      Get_Curvature (Model, X, Curved);
      Value := Enclosure_Of (0.0);
      Add_Dot (Value, Minimize, Model.Linear.Cost, X);
      Add_Scaled (Value, 0.5, Curved);
      if Curved.Valid then
         Lemmas.Lemma_Scaled_Distance
           (Exact (0.5), Curvature (Model, Exact (X)),
            Exact (Curved.Mid), Exact (Curved.Rad));
      end if;
      pragma Assert (Exact (0.5) = 0.5);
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
      Slack     : Tolerance) return Boolean
   is
      Value : Enclosure;
   begin
      Get_Value (Model, X, Value);
      return Surely_Near (Value, Objective, Slack);
   end Verify_Objective;

   --  Every value of E is at least this far from zero.
   function Least_Size (E : Enclosure) return Radius
   with
     Global => null,
     Pre    => E.Valid,
     Post   => Least_Size'Result = 0.0
       or else Exact (Least_Size'Result)
                 <= abs Exact (E.Mid) - Exact (E.Rad)
   is
      Low : constant Long_Float :=
        Lower_End (if E.Mid >= 0.0 then E else Opposite (E));
   begin
      return (if Low in Radius then Low else 0.0);
   end Least_Size;

   --  The reduced cost of column J for the gradient at X; Size is a size
   --  that its element of the gradient surely has.
   procedure Get_QP_Reduced_Cost
     (Model : Quadratic_Problem;
      X, Y  : Vector;
      J     : Index;
      D     : out Enclosure;
      Size  : out Radius)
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
       and then Exact (Size) <= Scale_Of (Gradient (Model, Exact (X)) (J))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      G : constant Real_Vector := Gradient (Model, Exact (X)) with Ghost;
   begin
      D := Enclosure_Of (Model.Linear.Cost (J));
      Add_Row_Product (D, Model.Q, J, X);
      pragma Assert (Encloses (D, G (J)));
      Size := Larger (1.0, (if D.Valid then Least_Size (D) else 0.0));
      pragma Assert (Exact (Size) <= Scale_Of (G (J)));
      Subtract_Column_Product (D, Model.Linear.A, J, Minimize, Y);
   end Get_QP_Reduced_Cost;

   --  The Tangent_Bound of X and Y, for Curved = X * Q * X
   procedure Bound_QP
     (Model  : Quadratic_Problem;
      X, Y   : Vector;
      Curved : Enclosure;
      Slack  : Tolerance;
      Total  : out Enclosure;
      Good   : out Boolean)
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
                Oriented (Minimize, Y), Exact (Slack)))
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      G : constant Real_Vector := Gradient (Model, Exact (X)) with Ghost;
      P : constant Real_Vector := Oriented (Minimize, Y) with Ghost;
      D           : Enclosure;
      Size, Limit : Radius;
   begin
      Total := Enclosure_Of (0.0);
      Add_Rows (Total, Good, Model.Linear, Minimize, Y);
      for J in 1 .. Model.Num_Vars loop
         Get_QP_Reduced_Cost (Model, X, Y, J, D, Size);
         Limit := Product_Down (Slack, Size);
         Lemmas.Lemma_Times_Monotonic
           (Exact (Size), Scale_Of (G (J)), Exact (Slack));
         pragma Assert
           (Exact (Limit) <= Exact (Slack) * Scale_Of (G (J)));
         Good := Good
           and then Surely_Signed
                      (D, Model.Linear.Lower (J), Model.Linear.Upper (J),
                       Limit);
         Add_Bound_Term
           (Total, D, Model.Linear.Lower (J), Model.Linear.Upper (J));
         if D.Valid then
            Lemmas.Lemma_Bound_Term_Lipschitz
              (Reduced_Cost (Model.Linear, G, P, J),
               Exact (D.Mid), Exact (D.Rad),
               Model.Linear.Lower (J), Model.Linear.Upper (J),
               Exact (Bound_Size
                        (Model.Linear.Lower (J), Model.Linear.Upper (J))));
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
                 (if not Has_Lower (Model.Linear.Lower (K))
                  then Reduced_Cost (Model.Linear, G, P, K)
                         <= Exact (Slack) * Scale_Of (G (K)))
                 and then
                 (if not Has_Upper (Model.Linear.Upper (K))
                  then Reduced_Cost (Model.Linear, G, P, K)
                         >= 0.0 - Exact (Slack) * Scale_Of (G (K)))));
      end loop;
      pragma Assert (Encloses (Total, Dual_Value (Model.Linear, G, P)));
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
     (Model  : Quadratic_Problem;
      Answer : Solution;
      Slack  : Tolerances := Default_Tolerances) return Boolean
   is
      Curved : Enclosure;
      Total  : Enclosure;
      Good   : Boolean;
   begin
      if not Verify_Feasible (Model.Linear, Answer.X, Slack.Primal)
        or else
          not Verify_Objective (Model, Answer.X, Answer.Objective, Slack.Gap)
        or else
          not Verify_Gap
                (Minimize, Answer.Objective, Answer.Dual_Bound, Slack.Gap)
      then
         return False;
      end if;
      Get_Curvature (Model, Answer.X, Curved);
      Bound_QP
        (Model, Answer.X, Answer.Row_Dual, Curved, Slack.Dual, Total, Good);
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
         pragma Assert (Encloses (E, G (J)));
         Add_Scaled (Slope, Ray (J), E);
         if E.Valid then
            Lemmas.Lemma_Scaled_Distance
              (R (J), G (J), Exact (E.Mid), Exact (E.Rad));
         end if;
         pragma Loop_Invariant
           (Has_Added (Slope, Slope'Loop_Entry, Dot (G, R, J)));
      end loop;
   end Get_Slope;

   function Verify_Unbounded
     (Model  : Quadratic_Problem;
      X, Ray : Vector;
      Slack  : Tolerances := Default_Tolerances) return Boolean
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      E     : Enclosure;
      Rate  : Long_Float;
      Limit : Radius;
      Fall  : constant Real := Descent (Model, X, Ray) with Ghost;
   begin
      if not Verify_Feasible (Model.Linear, X, Slack.Primal) then
         return False;
      end if;
      Get_Slope (Model, X, Ray, E);
      if not E.Valid then
         return False;
      end if;
      Rate := Lower_End (Opposite (E));
      if Rate <= 0.0 or else Rate > Finite_Float'Last then
         return False;
      end if;
      pragma Assert (Exact (Rate) > 0.0 and then Fall >= Exact (Rate));
      Limit := Product_Down (Slack.Dual, Rate);
      Lemmas.Lemma_Times_Monotonic (Exact (Rate), Fall, Exact (Slack.Dual));
      pragma Assert (Exact (Limit) <= Exact (Slack.Dual) * Fall);
      if not Stays_Within (Model.Linear, Ray, Limit) then
         return False;
      end if;
      Get_Curvature (Model, Ray, E);
      Lemmas.Lemma_Times_Monotonic
        (Exact (Limit), Exact (Slack.Dual) * Fall, Exact (Rate));
      Lemmas.Lemma_Times_Monotonic
        (Exact (Rate), Fall, Exact (Slack.Dual) * Fall);
      pragma Assert
        (Exact (Limit) * Exact (Rate) <= Exact (Slack.Dual) * Fall * Fall);
      return Surely_At_Most (E, Product_Down (Limit, Rate));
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
     (Model    : Quadratic_Problem;
      X        : Vector;
      Row_Dual : Vector;
      Slack    : Tolerance;
      Bound    : out Finite_Float;
      Proved   : out Boolean)
   is
      Curved : Enclosure;
      Total  : Enclosure;
      Low    : Long_Float;
   begin
      Bound := 0.0;
      Get_Curvature (Model, X, Curved);
      Bound_QP (Model, X, Row_Dual, Curved, Slack, Total, Proved);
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
     (Model  : Dense_Problem;
      Answer : in out Solution;
      Slack  : Tolerances := Default_Tolerances)
   is
      Proved : Boolean;
   begin
      Answer.Objective := Objective_Of (Model, Answer.X);
      Drop_Noise (Model, Model.Sense, Answer.Row_Dual);
      Get_Dual_Bound
        (Model, Answer.Row_Dual, Slack.Dual, Answer.Dual_Bound, Proved);
      Answer.Status := Optimal_Verified;
      if not Proved or else not Verify_LP_Optimal (Model, Answer, Slack) then
         Answer.Status := Numerical_Difficulties;
      end if;
   end Certify;

   procedure Certify
     (Model  : Quadratic_Problem;
      Answer : in out Solution;
      Slack  : Tolerances := Default_Tolerances)
   is
      Proved : Boolean;
   begin
      Answer.Objective := Objective_Of (Model, Answer.X);
      Drop_Noise (Model.Linear, Minimize, Answer.Row_Dual);
      Get_Dual_Bound
        (Model, Answer.X, Answer.Row_Dual, Slack.Dual, Answer.Dual_Bound,
         Proved);
      Answer.Status := Optimal_Verified;
      if not Proved or else not Verify_QP_Optimal (Model, Answer, Slack) then
         Answer.Status := Numerical_Difficulties;
      end if;
   end Certify;

end Optimization.Certificates;
