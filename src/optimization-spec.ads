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
  with Ghost, SPARK_Mode, Always_Terminates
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

   --  The sizes of the same products, added up: what the rounding errors of
   --  the sums are relative to

   function Row_Size
     (A : Matrix; I : Positive; X : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Row_Size (A, I, X, Last - 1)
             + abs Exact (A (I, Last)) * abs X (Last))
   with
     Global => null,
     Pre    => A'First (2) = 1 and then X'First = 1
       and then I in A'Range (1)
       and then Last <= A'Last (2) and then Last <= X'Last,
     Post   => Row_Size'Result >= 0.0,
     Subprogram_Variant => (Decreases => Last);

   function Column_Size
     (A : Matrix; J : Positive; Y : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Column_Size (A, J, Y, Last - 1)
             + abs Exact (A (Last, J)) * abs Y (Last))
   with
     Global => null,
     Pre    => A'First (1) = 1 and then Y'First = 1
       and then J in A'Range (2)
       and then Last <= A'Last (1) and then Last <= Y'Last,
     Post   => Column_Size'Result >= 0.0,
     Subprogram_Variant => (Decreases => Last);

   function Sizes (X : Real_Vector) return Real_Vector is
     ([for J in X'Range => abs X (J)])
   with
     Global => null,
     Post   => Sizes'Result'First = X'First
       and then Sizes'Result'Last = X'Last
       and then (for all J in X'Range => Sizes'Result (J) = abs X (J));

   function Are_Sizes (S : Real_Vector) return Boolean is
     (for all J in S'Range => S (J) >= 0.0)
   with Global => null;

   --------------------------------
   -- Problems, for minimization --
   --------------------------------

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

   --  The size of a bound, and one if that is less
   function Size_Of (Bound : Bound_Float) return Real is
     (Exact (Long_Float'Max (1.0, abs Bound)))
   with Global => null;

   --  How far below Lower, and above Upper, a value within Slack of them may
   --  be: Slack times the size of the bound
   function Lower_Limit (Lower : Bound_Float; Slack : Real) return Real is
     (Exact (Lower) - Slack * Size_Of (Lower))
   with Global => null;

   function Upper_Limit (Upper : Bound_Float; Slack : Real) return Real is
     (Exact (Upper) + Slack * Size_Of (Upper))
   with Global => null;

   --  Lower <= Value <= Upper within Slack, where those bounds exist
   function Within
     (Value : Real; Lower, Upper : Bound_Float; Slack : Real) return Boolean
   is
     ((if Has_Lower (Lower) then Value >= Lower_Limit (Lower, Slack))
      and then
      (if Has_Upper (Upper) then Value <= Upper_Limit (Upper, Slack)))
   with Global => null;

   --  Every variable has a lower and an upper bound.
   function Has_All_Bounds (Model : Dense_Problem) return Boolean is
     (for all J in 1 .. Model.Num_Vars =>
        Has_Lower (Model.Lower (J)) and then Has_Upper (Model.Upper (J)))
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

   -----------------
   -- Dual bounds --
   -----------------

   --  The least value of D * V for V in Lower .. Upper, as far as that is
   --  finite: a term that an absent bound would make infinite counts as zero.
   function Bound_Term
     (D : Real; Lower, Upper : Bound_Float) return Real
   is
     (if D >= 0.0
      then (if Has_Lower (Lower) then D * Exact (Lower) else 0.0)
      else (if Has_Upper (Upper) then D * Exact (Upper) else 0.0))
   with Global => null;

   --  How much less than Bound_Term the product can be, per unit of Slack,
   --  for a V that is only Within Slack of the bounds
   function Give (D : Real; Lower, Upper : Bound_Float) return Real is
     (if D >= 0.0
      then (if Has_Lower (Lower) then D * Size_Of (Lower) else 0.0)
      else (if Has_Upper (Upper) then (0.0 - D) * Size_Of (Upper) else 0.0))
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

   --  The same sums of what each of the terms can Give

   function Rows_Give
     (Model : Dense_Problem; Y : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Rows_Give (Model, Y, Last - 1)
             + Give (Y (Last), Model.Row_Min (Last), Model.Row_Max (Last)))
   with
     Global => null,
     Pre    => Are_Multipliers (Model, Y) and then Last <= Model.Num_Rows,
     Subprogram_Variant => (Decreases => Last);

   function Columns_Give
     (Model : Dense_Problem; C, Y : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Columns_Give (Model, C, Y, Last - 1)
             + Give (Reduced_Cost (Model, C, Y, Last),
                     Model.Lower (Last), Model.Upper (Last)))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Are_Multipliers (Model, Y)
       and then Last <= Model.Num_Vars,
     Subprogram_Variant => (Decreases => Last);

   function Dual_Give
     (Model : Dense_Problem; C, Y : Real_Vector) return Real
   is
     (Rows_Give (Model, Y, Model.Num_Rows)
        + Columns_Give (Model, C, Y, Model.Num_Vars))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Are_Multipliers (Model, Y);

   --  What the terms of Reduced_Cost add up to in size; S has the sizes of
   --  those that make up the gradient.
   function Terms_Size
     (Model : Dense_Problem; S, Y : Real_Vector; J : Positive) return Real
   is
     (S (J) + Column_Size (Model.A, J, Y, Model.Num_Rows))
   with
     Global => null,
     Pre    => Is_Point (Model, S) and then Are_Multipliers (Model, Y)
       and then J <= Model.Num_Vars;

   --  Bound_Term counts nothing as zero that is not: where a bound is absent,
   --  D does not have the sign that needs it, but for Slack.
   function Sign_Agrees
     (D : Real; Lower, Upper : Bound_Float; Slack : Real) return Boolean
   is
     ((if not Has_Lower (Lower) then D <= Slack)
      and then (if not Has_Upper (Upper) then D >= 0.0 - Slack))
   with Global => null;

   --  This holds for all terms of Dual_Value: exactly for the rows, and for
   --  the columns but for rounding errors, at most Slack times the size of
   --  the terms that cancel each other in the reduced cost.
   function Signs_Agree
     (Model : Dense_Problem; C, S, Y : Real_Vector; Slack : Real)
      return Boolean
   is
     ((for all I in 1 .. Model.Num_Rows =>
         Sign_Agrees (Y (I), Model.Row_Min (I), Model.Row_Max (I), 0.0))
      and then
      (for all J in 1 .. Model.Num_Vars =>
         Sign_Agrees
           (Reduced_Cost (Model, C, Y, J), Model.Lower (J), Model.Upper (J),
            Slack * Terms_Size (Model, S, Y, J))))
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Is_Point (Model, S)
       and then Are_Multipliers (Model, Y);

   --  The sizes of all products that a proof adds up for the point X in the
   --  columns of the variables that lack a bound: only there can the Slack in
   --  Signs_Agree matter.
   function Loose_Size
     (Model : Dense_Problem; S, Y, X : Real_Vector; Last : Natural)
      return Real
   is
     (if Last = 0 then 0.0
      else Loose_Size (Model, S, Y, X, Last - 1)
             + (if Has_Lower (Model.Lower (Last))
                  and then Has_Upper (Model.Upper (Last))
                then 0.0
                else Terms_Size (Model, S, Y, Last) * abs X (Last)))
   with
     Global => null,
     Pre    => Is_Point (Model, S) and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X)
       and then Last <= Model.Num_Vars,
     Subprogram_Variant => (Decreases => Last);

   ------------------
   -- Certificates --
   ------------------

   function Relative (Slack : Tolerance; Size : Long_Float) return Real is
     (Exact (Slack) * Exact (Long_Float'Max (1.0, abs Size)))
   with Global => null;

   --  Answer.X satisfies the constraints within Slack.Primal, Objective is
   --  its objective value within Slack.Gap, Dual_Bound is what Row_Dual
   --  proves, and the two are at most Slack.Gap apart.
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
        (Model, Min_Cost (Model), Sizes (Min_Cost (Model)),
         Oriented (Model.Sense, Answer.Row_Dual), Exact (Slack.Dual))
      and then
      Oriented (Model.Sense, Answer.Dual_Bound)
        <= Dual_Value
             (Model, Min_Cost (Model),
              Oriented (Model.Sense, Answer.Row_Dual))
      and then
      abs (Oriented (Model.Sense, Answer.Objective)
             - Oriented (Model.Sense, Answer.Dual_Bound))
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

   --  How much smaller that is, per unit of Slack, for a point that satisfies
   --  the constraints only within Slack
   function Contradiction_Give
     (Model : Dense_Problem; Farkas : Vector) return Real
   is (Dual_Give (Model, No_Cost (Model), Oriented (Minimize, Farkas)))
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows;

   --  No point satisfies the constraints, not even within Slack.Primal
   --  (Theorem_Infeasible).
   function Proves_Infeasible
     (Model : Dense_Problem; Farkas : Vector; Slack : Tolerances)
      return Boolean
   is
     (Contradiction (Model, Farkas)
        > Exact (Slack.Primal) * Contradiction_Give (Model, Farkas)
      and then
      Signs_Agree
        (Model, No_Cost (Model), No_Cost (Model), Oriented (Minimize, Farkas),
         Exact (Slack.Dual)))
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows;

   --  How much the objective improves along Ray, per unit of step
   function Descent (Model : Dense_Problem; Ray : Vector) return Real is
     (0.0 - Dot (Min_Cost (Model), Exact (Ray), Model.Num_Vars))
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  Change moves a value towards none of its bounds, but for Slack.
   function Is_Still
     (Change : Real; Lower, Upper : Bound_Float; Slack : Real) return Boolean
   is
     ((if Has_Lower (Lower) then Change >= 0.0 - Slack)
      and then (if Has_Upper (Upper) then Change <= Slack))
   with Global => null;

   --  A step along Ray goes beyond no bound of a variable. It moves no row
   --  towards a bound but for rounding errors: at most Slack times the size
   --  of the products that cancel each other in the row.
   function Stays_Inside
     (Model : Dense_Problem; Ray : Vector; Slack : Real) return Boolean
   is
     ((for all J in 1 .. Model.Num_Vars =>
         (if Has_Lower (Model.Lower (J)) then Ray (J) >= 0.0)
         and then (if Has_Upper (Model.Upper (J)) then Ray (J) <= 0.0))
      and then
      (for all I in 1 .. Model.Num_Rows =>
         Is_Still
           (Row_Product (Model.A, I, Exact (Ray), Model.Num_Vars),
            Model.Row_Min (I), Model.Row_Max (I),
            Slack * Row_Size (Model.A, I, Exact (Ray), Model.Num_Vars))))
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  From X, which is feasible within Slack.Primal, the objective improves
   --  without end along Ray, by more than rounding errors could explain, and
   --  no variable or row leaves its bounds (Theorem_Unbounded).
   function Proves_Unbounded
     (Model : Dense_Problem; X, Ray : Vector; Slack : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model, Exact (X), Exact (Slack.Primal))
      and then
      Descent (Model, Ray)
        > Exact (Slack.Dual)
            * Dot (Sizes (Min_Cost (Model)), Sizes (Exact (Ray)),
                   Model.Num_Vars)
      and then Stays_Inside (Model, Ray, Exact (Slack.Dual)))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   ------------------------
   -- Quadratic programs --
   ------------------------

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
       and then V'Last in 0 .. Q'Last (2),
     Subprogram_Variant => (Decreases => Last);

   --  The sizes of the same products, added up
   function Bilinear_Size
     (Q : Matrix; U, V : Real_Vector; Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Bilinear_Size (Q, U, V, Last - 1)
             + abs U (Last) * Row_Size (Q, Last, V, V'Last))
   with
     Global => null,
     Pre    => Q'First (1) = 1 and then Q'First (2) = 1
       and then U'First = 1 and then V'First = 1
       and then Last <= Q'Last (1) and then Last <= U'Last
       and then V'Last in 0 .. Q'Last (2),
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

   --  The sizes of the terms of that
   function Gradient_Size
     (Model : Quadratic_Problem; X : Real_Vector) return Real_Vector
   is
     ([for J in 1 .. Model.Num_Vars =>
         abs Exact (Model.Linear.Cost (J))
           + Row_Size (Model.Q, J, X, Model.Num_Vars)])
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   => Gradient_Size'Result'First = 1
       and then Gradient_Size'Result'Last = Model.Num_Vars
       and then (for all J in 1 .. Model.Num_Vars =>
                   Gradient_Size'Result (J) =
                     abs Exact (Model.Linear.Cost (J))
                       + Row_Size (Model.Q, J, X, Model.Num_Vars));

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
   --  is feasible within Slack.Primal, and its value at most Slack.Gap from
   --  the bound that its own gradient and Row_Dual prove.
   function Proves_Optimal
     (Model : Quadratic_Problem; Answer : Solution; Slack : Tolerances)
      return Boolean
   is
     (Model.Linear.Sense = Minimize
      and then Is_Symmetric (Model.Q)
      and then
      Is_Feasible (Model.Linear, Exact (Answer.X), Exact (Slack.Primal))
      and then
      abs (Objective_Value (Model, Exact (Answer.X))
             - Exact (Answer.Objective))
        <= Relative (Slack.Gap, Answer.Objective)
      and then
      Signs_Agree
        (Model.Linear, Gradient (Model, Exact (Answer.X)),
         Gradient_Size (Model, Exact (Answer.X)),
         Oriented (Minimize, Answer.Row_Dual), Exact (Slack.Dual))
      and then
      Exact (Answer.Dual_Bound)
        <= Tangent_Bound
             (Model, Exact (Answer.X), Oriented (Minimize, Answer.Row_Dual))
      and then
      abs (Exact (Answer.Objective) - Exact (Answer.Dual_Bound))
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

   --  The same as for a linear program: the objective falls at X along Ray,
   --  and has no curvature there, both but for rounding errors
   --  (Theorem_QP_Unbounded).
   function Proves_Unbounded
     (Model : Quadratic_Problem; X, Ray : Vector; Slack : Tolerances)
      return Boolean
   is
     (Model.Linear.Sense = Minimize
      and then Is_Symmetric (Model.Q)
      and then Is_Feasible (Model.Linear, Exact (X), Exact (Slack.Primal))
      and then
      Descent (Model, X, Ray)
        > Exact (Slack.Dual)
            * Dot (Gradient_Size (Model, Exact (X)), Sizes (Exact (Ray)),
                   Model.Num_Vars)
      and then Stays_Inside (Model.Linear, Ray, Exact (Slack.Dual))
      and then
      Curvature (Model, Exact (Ray))
        <= Exact (Slack.Dual)
             * Bilinear_Size (Model.Q, Exact (Ray), Exact (Ray),
                              Model.Num_Vars))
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
