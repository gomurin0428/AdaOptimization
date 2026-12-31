pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Ada.Numerics.Big_Numbers.Big_Reals;
with Optimization.Types;

--  What the certificates of linear and quadratic programs mean, in exact real
--  arithmetic. GNATprove maps Big_Real to the mathematical reals; no build
--  of the library runs this package (contracts.adc).
--
--  Problems are stated for minimization here: Min_Cost and Oriented change
--  the signs of the costs and of the row multipliers of a maximization.
--
--  The expressions write 0.0 - X where -X is meant: GNATprove 16.1 fails on
--  the unary minus of Big_Real in an expression function.
package Optimization.Spec
  with Ghost, SPARK_Mode
is
   use Ada.Numerics.Big_Numbers.Big_Reals;
   use Optimization.Types;

   subtype Real is Valid_Big_Real;

   package Conversions is new Float_Conversions (Long_Float);

   --  The number that a float stands for
   function Exact (X : Long_Float) return Real is
     (Conversions.To_Big_Real (X))
   with Global => null;

   type Real_Vector is array (Positive range <>) of Real;

   function Exact (X : Vector) return Real_Vector is
     ([for J in X'Range => Exact (X (J))])
   with
     Global => null,
     Post   => Exact'Result'First = X'First
       and then Exact'Result'Last = X'Last
       and then (for all J in X'Range => Exact'Result (J) = Exact (X (J)));

   ----------
   -- Sums --
   ----------

   --  C (1) * X (1) + ... + C (Last) * X (Last)
   function Dot (C, X : Real_Vector; Last : Natural) return Real is
     (if Last = 0 then 0.0 else Dot (C, X, Last - 1) + C (Last) * X (Last))
   with
     Global => null,
     Pre    => C'First = 1 and then X'First = 1
       and then Last <= C'Last and then Last <= X'Last,
     Subprogram_Variant => (Decreases => Last);

   --  Row I of A times X, up to column Last
   function Row_Product
     (A : Matrix; I : Positive; X : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Row_Product (A, I, X, Last - 1) + Exact (A (I, Last)) * X (Last))
   with
     Global => null,
     Pre    => A'First (2) = 1 and then X'First = 1
       and then I in A'Range (1)
       and then Last <= A'Last (2) and then Last <= X'Last,
     Subprogram_Variant => (Decreases => Last);

   --  Column J of A times Y, up to row Last
   function Column_Product
     (A : Matrix; J : Positive; Y : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Column_Product (A, J, Y, Last - 1) + Exact (A (Last, J)) * Y (Last))
   with
     Global => null,
     Pre    => A'First (1) = 1 and then Y'First = 1
       and then J in A'Range (2)
       and then Last <= A'Last (1) and then Last <= Y'Last,
     Subprogram_Variant => (Decreases => Last);

   ---------------------------------
   -- Problems, for minimization --
   ---------------------------------

   function Oriented
     (Sense : Objective_Sense; C : Coeff_Vector) return Real_Vector
   is
     ([for J in C'Range =>
         (if Sense = Minimize then Exact (C (J))
          else 0.0 - Exact (C (J)))])
   with
     Global => null,
     Post   => Oriented'Result'First = C'First
       and then Oriented'Result'Last = C'Last
       and then (for all J in C'Range =>
                   Oriented'Result (J) =
                     (if Sense = Minimize then Exact (C (J))
                      else 0.0 - Exact (C (J))));

   function Oriented
     (Sense : Objective_Sense; Y : Vector) return Real_Vector
   is
     ([for I in Y'Range =>
         (if Sense = Minimize then Exact (Y (I))
          else 0.0 - Exact (Y (I)))])
   with
     Global => null,
     Post   => Oriented'Result'First = Y'First
       and then Oriented'Result'Last = Y'Last
       and then (for all I in Y'Range =>
                   Oriented'Result (I) =
                     (if Sense = Minimize then Exact (Y (I))
                      else 0.0 - Exact (Y (I))));

   function Min_Cost (Model : Dense_Problem) return Real_Vector is
     (Oriented (Model.Sense, Model.Cost))
   with
     Global => null,
     Post   => Min_Cost'Result'First = 1
       and then Min_Cost'Result'Last = Model.Num_Vars;

   function Oriented (Sense : Objective_Sense; Value : Long_Float) return Real
   is (if Sense = Minimize then Exact (Value) else 0.0 - Exact (Value))
   with Global => null;

   --  How far below Lower, and above Upper, a value within Slack of them may
   --  be: Slack times the size of the bound, or Slack where that is less
   --  than one
   function Lower_Limit (Lower : Bound_Float; Slack : Real) return Real is
     (Exact (Lower) - Slack * Exact (Long_Float'Max (1.0, abs Lower)))
   with Global => null;

   function Upper_Limit (Upper : Bound_Float; Slack : Real) return Real is
     (Exact (Upper) + Slack * Exact (Long_Float'Max (1.0, abs Upper)))
   with Global => null;

   --  Lower <= Value <= Upper within Slack, where those bounds exist
   function Within
     (Value : Real; Lower, Upper : Bound_Float; Slack : Real) return Boolean
   is
     ((if Has_Lower (Lower) then Value >= Lower_Limit (Lower, Slack))
      and then
      (if Has_Upper (Upper) then Value <= Upper_Limit (Upper, Slack)))
   with Global => null;

   function Is_Point (Model : Dense_Problem; X : Real_Vector) return Boolean is
     (X'First = 1 and then X'Last = Model.Num_Vars)
   with Global => null;

   function Are_Multipliers
     (Model : Dense_Problem; Y : Real_Vector) return Boolean
   is
     (Y'First = 1 and then Y'Last = Model.Num_Rows)
   with Global => null;

   --  X satisfies the constraints, give or take Slack
   function Is_Feasible
     (Model : Dense_Problem; X : Real_Vector; Slack : Real) return Boolean
   is
     ((for all J in 1 .. Model.Num_Vars =>
         Within (X (J), Model.Lower (J), Model.Upper (J), Slack))
      and then
      (for all I in 1 .. Model.Num_Rows =>
         Within (Row_Product (Model.A, I, X, Model.Num_Vars),
                 Model.Row_Min (I), Model.Row_Max (I), Slack)))
   with
     Global => null,
     Pre    => Is_Point (Model, X);

   -------------------
   -- Dual bounds --
   -------------------

   --  The least value of D * V for V in Lower .. Upper, as far as that is
   --  finite: a term that an absent bound would make infinite counts as zero.
   function Bound_Term
     (D : Real; Lower, Upper : Bound_Float) return Real
   is
     (if D >= 0.0
      then (if Has_Lower (Lower) then D * Exact (Lower) else 0.0)
      else (if Has_Upper (Upper) then D * Exact (Upper) else 0.0))
   with Global => null;

   --  What the row multipliers Y leave of the gradient C in column J
   function Reduced_Cost
     (Model : Dense_Problem; C, Y : Real_Vector; J : Positive) return Real
   is
     (C (J) - Column_Product (Model.A, J, Y, Model.Num_Rows))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Are_Multipliers (Model, Y)
       and then J <= Model.Num_Vars;

   function Rows_Bound
     (Model : Dense_Problem; Y : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Rows_Bound (Model, Y, Last - 1)
             + Bound_Term (Y (Last), Model.Row_Min (Last),
                           Model.Row_Max (Last)))
   with
     Global => null,
     Pre    => Are_Multipliers (Model, Y) and then Last <= Model.Num_Rows,
     Subprogram_Variant => (Decreases => Last);

   function Columns_Bound
     (Model : Dense_Problem; C, Y : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Columns_Bound (Model, C, Y, Last - 1)
             + Bound_Term (Reduced_Cost (Model, C, Y, Last),
                           Model.Lower (Last), Model.Upper (Last)))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Are_Multipliers (Model, Y)
       and then Last <= Model.Num_Vars,
     Subprogram_Variant => (Decreases => Last);

   --  The Lagrangian bound that the multipliers Y prove for the least value
   --  of C * X over the feasible points X (Lemma_Weak_Duality)
   function Dual_Value
     (Model : Dense_Problem; C, Y : Real_Vector) return Real
   is
     (Rows_Bound (Model, Y, Model.Num_Rows)
        + Columns_Bound (Model, C, Y, Model.Num_Vars))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Are_Multipliers (Model, Y);

   --  The size of X where that is above one
   function Scale_Of (X : Real) return Real is
     (if abs X > 1.0 then abs X else 1.0)
   with
     Global => null,
     Post   => Scale_Of'Result >= 1.0;

   --  The terms that Dual_Value counts as zero are zero for the rows, and
   --  for the columns their factors are at most Slack, relative to the cost.
   function Signs_Agree
     (Model : Dense_Problem; C, Y : Real_Vector; Slack : Real) return Boolean
   is
     ((for all I in 1 .. Model.Num_Rows =>
         (if not Has_Lower (Model.Row_Min (I)) then Y (I) <= 0.0)
         and then (if not Has_Upper (Model.Row_Max (I)) then Y (I) >= 0.0))
      and then
      (for all J in 1 .. Model.Num_Vars =>
         (if not Has_Lower (Model.Lower (J))
          then Reduced_Cost (Model, C, Y, J) <= Slack * Scale_Of (C (J)))
         and then
         (if not Has_Upper (Model.Upper (J))
          then Reduced_Cost (Model, C, Y, J)
                 >= 0.0 - Slack * Scale_Of (C (J)))))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Are_Multipliers (Model, Y);

   --  The sum of the sizes of the variables of X that lack a bound, each
   --  times that of its cost where this is above one: only these variables
   --  can make use of the Slack in Signs_Agree.
   function Unbounded_Size
     (Model : Dense_Problem; C, X : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Unbounded_Size (Model, C, X, Last - 1)
             + (if Has_Lower (Model.Lower (Last))
                  and then Has_Upper (Model.Upper (Last))
                then 0.0 else Scale_Of (C (Last)) * abs X (Last)))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Is_Point (Model, X)
       and then Last <= Model.Num_Vars,
     Subprogram_Variant => (Decreases => Last);

   ------------------
   -- Certificates --
   ------------------

   function Relative (Slack : Tolerance; Size : Long_Float) return Real is
     (Exact (Slack) * Exact (Long_Float'Max (1.0, abs Size)))
   with Global => null;

   --  Answer.X satisfies the constraints within Slack.Primal, Objective is
   --  its objective value, Dual_Bound is what Row_Dual proves, and the two
   --  are at most Slack.Gap apart.
   function Proves_Optimal
     (Model : Dense_Problem; Answer : Solution; Slack : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model, Exact (Answer.X), Exact (Slack.Primal))
      and then
      abs (Dot (Min_Cost (Model), Exact (Answer.X), Model.Num_Vars)
             - Oriented (Model.Sense, Answer.Objective))
        <= Relative (Slack.Gap, Answer.Objective)
      and then
      Signs_Agree
        (Model, Min_Cost (Model), Oriented (Model.Sense, Answer.Row_Dual),
         Exact (Slack.Dual))
      and then
      Oriented (Model.Sense, Answer.Dual_Bound)
        <= Dual_Value
             (Model, Min_Cost (Model),
              Oriented (Model.Sense, Answer.Row_Dual))
      and then
      Oriented (Model.Sense, Answer.Objective)
        - Oriented (Model.Sense, Answer.Dual_Bound)
        <= Relative (Slack.Gap, Answer.Objective))
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer);

   --  The objective of the proofs of infeasibility
   function No_Cost (Model : Dense_Problem) return Real_Vector is
     ([for J in 1 .. Model.Num_Vars => 0.0])
   with
     Global => null,
     Post   => No_Cost'Result'First = 1
       and then No_Cost'Result'Last = Model.Num_Vars
       and then (for all J in 1 .. Model.Num_Vars =>
                   No_Cost'Result (J) = 0.0);

   --  What Farkas proves about the objective value zero of every feasible
   --  point: that it is at least this
   function Contradiction (Model : Dense_Problem; Farkas : Vector) return Real
   is (Dual_Value (Model, No_Cost (Model), Oriented (Minimize, Farkas)))
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows;

   --  No feasible point exists, except perhaps where the variables that lack
   --  a bound are 1 / Slack or more in total (Theorem_Infeasible).
   function Proves_Infeasible
     (Model : Dense_Problem; Farkas : Vector; Slack : Tolerance)
      return Boolean
   is
     (Contradiction (Model, Farkas) > 0.0
      and then
      Signs_Agree
        (Model, No_Cost (Model), Oriented (Minimize, Farkas),
         Exact (Slack) * Contradiction (Model, Farkas)))
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows;

   --  How much the objective improves along Ray, per unit of step
   function Descent (Model : Dense_Problem; Ray : Vector) return Real is
     (0.0 - Dot (Min_Cost (Model), Exact (Ray), Model.Num_Vars))
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  A step along Ray goes beyond no bound of a variable, and moves no row
   --  towards a bound by more than Drift.
   function Stays_Inside
     (Model : Dense_Problem; Ray : Vector; Drift : Real) return Boolean
   is
     ((for all J in 1 .. Model.Num_Vars =>
         (if Has_Lower (Model.Lower (J)) then Ray (J) >= 0.0)
         and then (if Has_Upper (Model.Upper (J)) then Ray (J) <= 0.0))
      and then
      (for all I in 1 .. Model.Num_Rows =>
         (if Has_Lower (Model.Row_Min (I))
          then Row_Product (Model.A, I, Exact (Ray), Model.Num_Vars)
                 >= 0.0 - Drift)
         and then
         (if Has_Upper (Model.Row_Max (I))
          then Row_Product (Model.A, I, Exact (Ray), Model.Num_Vars)
                 <= Drift)))
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  From X, which is feasible within Slack.Primal, the objective improves
   --  without end along Ray; no variable leaves its bounds, and a row moves
   --  towards a bound by at most Slack.Dual per unit of improvement
   --  (Theorem_Unbounded).
   function Proves_Unbounded
     (Model : Dense_Problem; X, Ray : Vector; Slack : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model, Exact (X), Exact (Slack.Primal))
      and then Descent (Model, Ray) > 0.0
      and then
      Stays_Inside
        (Model, Ray, Exact (Slack.Dual) * Descent (Model, Ray)))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   -------------------------
   -- Quadratic programs --
   -------------------------

   --  U (1) * (row 1 of Q * V) + ... + U (Last) * (row Last of Q * V)
   function Bilinear
     (Q : Matrix; U, V : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Bilinear (Q, U, V, Last - 1)
             + U (Last) * Row_Product (Q, Last, V, V'Last))
   with
     Global => null,
     Pre    => Q'First (1) = 1 and then Q'First (2) = 1
       and then U'First = 1 and then V'First = 1
       and then Last <= Q'Last (1) and then Last <= U'Last
       and then V'Last <= Q'Last (2),
     Subprogram_Variant => (Decreases => Last);

   --  X * Q * X, twice the quadratic part of the objective at X
   function Curvature (Model : Quadratic_Problem; X : Real_Vector) return Real
   is (Bilinear (Model.Q, X, X, Model.Num_Vars))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars;

   function Objective_Value
     (Model : Quadratic_Problem; X : Real_Vector) return Real
   is
     (0.5 * Curvature (Model, X)
        + Dot (Oriented (Minimize, Model.Linear.Cost), X, Model.Num_Vars))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars;

   --  Q * X + Cost
   function Gradient
     (Model : Quadratic_Problem; X : Real_Vector) return Real_Vector
   is
     ([for J in 1 .. Model.Num_Vars =>
         Exact (Model.Linear.Cost (J))
           + Row_Product (Model.Q, J, X, Model.Num_Vars)])
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   => Gradient'Result'First = 1
       and then Gradient'Result'Last = Model.Num_Vars
       and then (for all J in 1 .. Model.Num_Vars =>
                   Gradient'Result (J) =
                     Exact (Model.Linear.Cost (J))
                       + Row_Product (Model.Q, J, X, Model.Num_Vars));

   --  The bound that the tangent of the objective at X and the multipliers Y
   --  prove for a convex objective (Theorem_QP_Optimal)
   function Tangent_Bound
     (Model : Quadratic_Problem; X, Y : Real_Vector) return Real
   is
     (Dual_Value (Model.Linear, Gradient (Model, X), Y)
        - 0.5 * Curvature (Model, X))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Y'First = 1 and then Y'Last = Model.Num_Rows;

   --  The Karush-Kuhn-Tucker conditions, as the gap that they close: Answer.X
   --  is feasible within Slack.Primal, and at most Slack.Gap above the bound
   --  that its own gradient and Row_Dual prove.
   function Proves_Optimal
     (Model : Quadratic_Problem; Answer : Solution; Slack : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model.Linear, Exact (Answer.X), Exact (Slack.Primal))
      and then
      abs (Objective_Value (Model, Exact (Answer.X))
             - Exact (Answer.Objective))
        <= Relative (Slack.Gap, Answer.Objective)
      and then
      Signs_Agree
        (Model.Linear, Gradient (Model, Exact (Answer.X)),
         Oriented (Minimize, Answer.Row_Dual), Exact (Slack.Dual))
      and then
      Exact (Answer.Dual_Bound)
        <= Tangent_Bound
             (Model, Exact (Answer.X), Oriented (Minimize, Answer.Row_Dual))
      and then
      Exact (Answer.Objective) - Exact (Answer.Dual_Bound)
        <= Relative (Slack.Gap, Answer.Objective))
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Answer);

   --  How fast the objective falls at X along Ray
   function Descent
     (Model : Quadratic_Problem; X, Ray : Vector) return Real
   is
     (0.0 - Dot (Gradient (Model, Exact (X)), Exact (Ray), Model.Num_Vars))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  The same as for a linear program, but for the curvature: a fall of F
   --  by the slope at X loses at most Slack.Dual / 2 * F * F of it again. So
   --  the objective falls by at least 1 / (2 * Slack.Dual) along Ray
   --  (Theorem_QP_Unbounded).
   function Proves_Unbounded
     (Model : Quadratic_Problem; X, Ray : Vector; Slack : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model.Linear, Exact (X), Exact (Slack.Primal))
      and then Descent (Model, X, Ray) > 0.0
      and then
      Stays_Inside
        (Model.Linear, Ray, Exact (Slack.Dual) * Descent (Model, X, Ray))
      and then
      Curvature (Model, Exact (Ray))
        <= Exact (Slack.Dual) * Descent (Model, X, Ray)
             * Descent (Model, X, Ray))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  The objective curves down along Ray: Q is not positive semidefinite.
   function Proves_Nonconvex
     (Model : Quadratic_Problem; Ray : Vector) return Boolean
   is
     (Curvature (Model, Exact (Ray)) < 0.0)
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars;

end Optimization.Spec;
