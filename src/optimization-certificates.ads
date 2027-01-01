pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Spec;
with Optimization.Types;

--  Checks of what a solver claims, independent of how it came to it.
--
--  Each check evaluates its conditions with a bound on the rounding error and
--  is True only if they hold in exact real arithmetic; that is what the
--  postconditions state and GNATprove proves. Optimization.Spec has the exact
--  conditions and Optimization.Spec.Lemmas the theorems that they imply,
--  such as that no feasible point beats an answer that Proves_Optimal by more
--  than the gap. A check that rounding leaves undecided is False.
--
--  The answers can come from any solver: the signs and the scale of the
--  multipliers are those that most solvers use (docs/formulations.md).
package Optimization.Certificates
  with SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   use Optimization.Types;
   use type Spec.Real;

   --  X satisfies the bounds and the rows, each within Tolerance times the
   --  size of its bound (or one, if that is larger).
   function Verify_Feasible
     (Model : Dense_Problem; X : Vector; Tolerance : Tolerance_Value := 1.0E-7)
      return Boolean
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   =>
       (if Verify_Feasible'Result
        then Spec.Is_Feasible (Model, Spec.Exact (X), Spec.Exact (Tolerance)));

   --  X satisfies row I more closely than that: within Tolerance.Primal
   --  itself, whatever the size of the bound is, give or take rounding errors
   --  (Spec.Close_Give).
   function Verify_Row
     (Model : Dense_Problem; X : Vector; I : Index; Tolerance : Tolerances)
      return Boolean
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then I <= Model.Num_Rows,
     Post   =>
       (if Verify_Row'Result
        then Spec.Holds_Closely (Model, I, Spec.Exact (X), Tolerance));

   --  The bounds of the variables keep row I out of its own bounds, by at
   --  least half of what Verify_Row lets a point of that size be beyond them.
   --  So where they leave only one point, one of the two is True.
   function Verify_Out_Of_Reach
     (Model : Dense_Problem; I : Index; Tolerance : Tolerances) return Boolean
   with
     Global => null,
     Pre    => I <= Model.Num_Rows,
     Post   =>
       (if Verify_Out_Of_Reach'Result
        then Spec.Is_Out_Of_Reach (Model, I));

   --  The objective value of X, rounded; nothing useful if the exact value is
   --  out of the range of Finite_Float
   function Objective_Of (Model : Dense_Problem; X : Vector)
      return Finite_Float
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars;

   --  Objective is the exact objective value of X, give or take Tolerance.
   function Verify_Objective
     (Model     : Dense_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerance_Value) return Boolean
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   =>
       (if Verify_Objective'Result
        then
          abs (Spec.Dot
                 (Spec.Min_Cost (Model), Spec.Exact (X), Model.Num_Vars)
               - Spec.Oriented (Model.Sense, Objective))
            <= Spec.Relative (Tolerance, Objective));

   --  Answer.X is feasible, Answer.Objective is its value, Answer.Dual_Bound
   --  is a bound that Answer.Row_Dual proves, and the two differ by no more
   --  than the gap.
   function Verify_LP_Optimal
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer),
     Post   =>
       (if Verify_LP_Optimal'Result
        then Spec.Proves_Optimal (Model, Answer, Tolerance));

   --  Answer.Farkas combines the rows into one that no point within the
   --  bounds of the variables satisfies, even if all bounds give way by
   --  Tolerance.Primal.
   function Verify_Infeasible
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer),
     Post   =>
       (if Verify_Infeasible'Result
        then Spec.Proves_Infeasible (Model, Answer.Farkas, Tolerance));

   --  The same for the multipliers of the rows by themselves
   function Verify_Infeasible
     (Model     : Dense_Problem;
      Farkas    : Vector;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows,
     Post   =>
       (if Verify_Infeasible'Result
        then Spec.Proves_Infeasible (Model, Farkas, Tolerance));

   --  From the feasible point Answer.X, the objective improves for ever along
   --  Answer.Ray.
   function Verify_Unbounded
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer),
     Post   =>
       (if Verify_Unbounded'Result
        then Spec.Proves_Unbounded (Model, Answer.X, Answer.Ray, Tolerance));

   --  The same for a point and a direction by themselves
   function Verify_Unbounded
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   =>
       (if Verify_Unbounded'Result
        then Spec.Proves_Unbounded (Model, X, Ray, Tolerance));

   --  The objective value is no further than Tolerance from the bound.
   function Verify_Gap
     (Sense            : Objective_Sense;
      Objective, Bound : Finite_Float;
      Tolerance        : Tolerance_Value) return Boolean
   with
     Global => null,
     Post   =>
       (if Verify_Gap'Result
        then abs (Spec.Oriented (Sense, Objective)
                    - Spec.Oriented (Sense, Bound))
               <= Spec.Relative (Tolerance, Objective));

   ------------------------
   -- Quadratic programs --
   ------------------------

   function Objective_Of (Model : Quadratic_Problem; X : Vector)
      return Finite_Float
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars;

   function Verify_Objective
     (Model     : Quadratic_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerance_Value) return Boolean
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   =>
       (if Verify_Objective'Result
        then
          abs (Spec.Objective_Value (Model, Spec.Exact (X))
               - Spec.Exact (Objective))
            <= Spec.Relative (Tolerance, Objective));

   --  The Karush-Kuhn-Tucker conditions of a quadratic program. They prove
   --  Answer optimal if Model.Q is positive semidefinite, which is for the
   --  caller to ensure.
   function Verify_QP_Optimal
     (Model     : Quadratic_Problem;
      Answer    : Solution;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Answer),
     Post   =>
       (if Verify_QP_Optimal'Result
        then Spec.Proves_Optimal (Model, Answer, Tolerance));

   --  X is feasible, and Ray a direction in which the objective falls from
   --  there without end.
   function Verify_Unbounded
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances := Default_Tolerances) return Boolean
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   =>
       (if Verify_Unbounded'Result
        then Spec.Proves_Unbounded (Model, X, Ray, Tolerance));

   --  The objective is not convex: it curves down along Ray.
   function Verify_Nonconvex
     (Model : Quadratic_Problem; Ray : Vector) return Boolean
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   =>
       (if Verify_Nonconvex'Result
        then Spec.Proves_Nonconvex (Model, Ray));

   --------------------------
   -- Completing an answer --
   --------------------------

   --  From Answer.X and Answer.Row_Dual, sets Objective, Dual_Bound and
   --  Status: Optimal_Verified if the answer passes Verify_LP_Optimal (or
   --  Verify_QP_Optimal) now, and else Numerical_Difficulties. Multipliers
   --  with a sign that only an absent bound would allow become zero first:
   --  most solvers leave some of the size of their rounding errors. This is
   --  the last step of the solvers here, and all that the answer of another
   --  one needs to be checked.
   procedure Certify
     (Model     : Dense_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances := Default_Tolerances)
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer),
     Post   =>
       (if Answer.Status = Optimal_Verified
        then Verify_LP_Optimal (Model, Answer, Tolerance)
        else Answer.Status = Numerical_Difficulties)
       and then Answer.Iterations = Answer.Iterations'Old;

   procedure Certify
     (Model     : Quadratic_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances := Default_Tolerances)
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Answer),
     Post   =>
       (if Answer.Status = Optimal_Verified
        then Verify_QP_Optimal (Model, Answer, Tolerance)
        else Answer.Status = Numerical_Difficulties)
       and then Answer.Iterations = Answer.Iterations'Old;

   -----------------
   -- Dual bounds --
   -----------------

   --  The best bound on the objective that Row_Dual proves, a
   --  value that Verify_LP_Optimal accepts as the Dual_Bound of the same
   --  multipliers. Proved is False where the multipliers have a sign that an
   --  absent bound does not allow.
   procedure Get_Dual_Bound
     (Model     : Dense_Problem;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean)
   with
     Global => null,
     Pre    => Row_Dual'First = 1 and then Row_Dual'Last = Model.Num_Rows,
     Post   =>
       (if Proved
        then Spec.Signs_Agree
               (Model, Spec.Min_Cost (Model),
                Spec.Sizes (Spec.Min_Cost (Model)),
                Spec.Oriented (Model.Sense, Row_Dual), Spec.Exact (Tolerance))
          and then
             Spec.Oriented (Model.Sense, Bound)
               <= Spec.Dual_Value
                    (Model, Spec.Min_Cost (Model),
                     Spec.Oriented (Model.Sense, Row_Dual)));

   --  The same for a quadratic program and the tangent of its objective at X
   procedure Get_Dual_Bound
     (Model     : Quadratic_Problem;
      X         : Vector;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Row_Dual'First = 1 and then Row_Dual'Last = Model.Num_Rows,
     Post   =>
       (if Proved
        then Spec.Signs_Agree
               (Model.Linear, Spec.Gradient (Model, Spec.Exact (X)),
                Spec.Gradient_Size (Model, Spec.Exact (X)),
                Spec.Oriented (Minimize, Row_Dual), Spec.Exact (Tolerance))
          and then
             Spec.Exact (Bound)
               <= Spec.Tangent_Bound
                    (Model, Spec.Exact (X),
                     Spec.Oriented (Minimize, Row_Dual)));

end Optimization.Certificates;
