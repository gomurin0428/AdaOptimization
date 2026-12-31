pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  Proof only: no build generates code for these lemmas, and only ignored
--  code calls them.
pragma Assertion_Policy (Ghost => Ignore);

--  Theorems about Optimization.Spec: why its certificates prove what they
--  claim about every point, not only about those that a solver saw.
package Optimization.Spec.Lemmas
  with Ghost, SPARK_Mode
is
   ---------------------
   -- Linear programs --
   ---------------------

   --  Weak duality. No feasible point has a smaller value of C * X than
   --  Dual_Value, but for Slack times the size of its unbounded variables:
   --  with bounds on every variable, or with exact signs, the bound holds as
   --  it stands.
   procedure Lemma_Weak_Duality
     (Model : Dense_Problem; C, Y, X : Real_Vector; Slack : Real)
   with
     Global => null,
     Pre    => Is_Point (Model, C)
       and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X)
       and then Slack >= 0.0
       and then Is_Feasible (Model, X, 0.0)
       and then Signs_Agree (Model, C, Y, Slack),
     Post   => Dot (C, X, Model.Num_Vars)
       >= Dual_Value (Model, C, Y)
            - Slack * Unbounded_Size (Model, C, X, Model.Num_Vars);

   --  An answer that Proves_Optimal is optimal: no feasible point Other has
   --  a better objective value than Answer.Objective by more than the gap.
   procedure Theorem_Optimal
     (Model  : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances;
      Other  : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer)
       and then Proves_Optimal (Model, Answer, Slack)
       and then Is_Point (Model, Other)
       and then Is_Feasible (Model, Other, 0.0),
     Post   => Dot (Min_Cost (Model), Other, Model.Num_Vars)
       >= Oriented (Model.Sense, Answer.Objective)
            - Relative (Slack.Gap, Answer.Objective)
            - Exact (Slack.Dual)
                * Unbounded_Size
                    (Model, Min_Cost (Model), Other, Model.Num_Vars);

   --  A model that Farkas Proves_Infeasible has no feasible point with
   --  unbounded variables of a total size below 1 / Slack. It has none at
   --  all if every variable has both bounds: Unbounded_Size is zero then.
   procedure Theorem_Infeasible
     (Model  : Dense_Problem;
      Farkas : Vector;
      Slack  : Tolerance;
      Other  : Real_Vector)
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows
       and then Proves_Infeasible (Model, Farkas, Slack)
       and then Is_Point (Model, Other),
     Post   =>
       (if Is_Feasible (Model, Other, 0.0)
        then Exact (Slack)
               * Unbounded_Size
                   (Model, No_Cost (Model), Other, Model.Num_Vars) >= 1.0);

   --  X + Step * Ray
   function Along (X, Ray : Real_Vector; Step : Real) return Real_Vector is
     ([for J in X'Range => X (J) + Step * Ray (J)])
   with
     Global => null,
     Pre    => X'First = 1 and then Ray'First = 1 and then X'Last = Ray'Last,
     Post   => Along'Result'First = 1 and then Along'Result'Last = X'Last
       and then (for all J in X'Range =>
                   Along'Result (J) = X (J) + Step * Ray (J));

   --  P satisfies the constraints within Slack, the rows give or take Drift
   --  more.
   function Is_Near_Feasible
     (Model : Dense_Problem; P : Real_Vector; Slack, Drift : Real)
      return Boolean
   is
     ((for all J in 1 .. Model.Num_Vars =>
         Within (P (J), Model.Lower (J), Model.Upper (J), Slack))
      and then
      (for all I in 1 .. Model.Num_Rows =>
         (if Has_Lower (Model.Row_Min (I))
          then Row_Product (Model.A, I, P, Model.Num_Vars)
                 >= Lower_Limit (Model.Row_Min (I), Slack) - Drift)
         and then
         (if Has_Upper (Model.Row_Max (I))
          then Row_Product (Model.A, I, P, Model.Num_Vars)
                 <= Upper_Limit (Model.Row_Max (I), Slack) + Drift)))
   with
     Global => null,
     Pre    => Is_Point (Model, P);

   --  Along a ray that Proves_Unbounded, a step of any size improves the
   --  objective by Step * Descent, keeps the variables within their bounds
   --  and moves the rows by at most Slack.Dual per unit of improvement.
   procedure Theorem_Unbounded
     (Model  : Dense_Problem;
      X, Ray : Vector;
      Slack  : Tolerances;
      Step   : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Proves_Unbounded (Model, X, Ray, Slack)
       and then Step >= 0.0,
     Post   =>
       Dot (Min_Cost (Model), Along (Exact (X), Exact (Ray), Step),
            Model.Num_Vars)
         = Dot (Min_Cost (Model), Exact (X), Model.Num_Vars)
             - Step * Descent (Model, Ray)
       and then
       Is_Near_Feasible
         (Model, Along (Exact (X), Exact (Ray), Step), Exact (Slack.Primal),
          Exact (Slack.Dual) * (Step * Descent (Model, Ray)));

   ------------------------
   -- Quadratic programs --
   ------------------------

   function Difference (U, V : Real_Vector) return Real_Vector is
     ([for J in U'Range => U (J) - V (J)])
   with
     Global => null,
     Pre    => U'First = 1 and then V'First = 1 and then U'Last = V'Last,
     Post   => Difference'Result'First = 1
       and then Difference'Result'Last = U'Last
       and then (for all J in U'Range =>
                   Difference'Result (J) = U (J) - V (J));

   --  An answer that Proves_Optimal is optimal for a convex objective: no
   --  feasible point Other has a better one by more than the gap. Convexity
   --  is needed only between the two points: the objective does not curve
   --  down from Answer.X to Other.
   procedure Theorem_QP_Optimal
     (Model  : Quadratic_Problem;
      Answer : Solution;
      Slack  : Tolerances;
      Other  : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Answer)
       and then Is_Symmetric (Model.Q)
       and then Proves_Optimal (Model, Answer, Slack)
       and then Is_Point (Model.Linear, Other)
       and then Is_Feasible (Model.Linear, Other, 0.0)
       and then Curvature
                  (Model, Difference (Other, Exact (Answer.X))) >= 0.0,
     Post   => Objective_Value (Model, Other)
       >= Exact (Answer.Objective)
            - Relative (Slack.Gap, Answer.Objective)
            - Exact (Slack.Dual)
                * Unbounded_Size
                    (Model.Linear, Gradient (Model, Exact (Answer.X)), Other,
                     Model.Num_Vars);

   --  Along a ray that Proves_Unbounded, a step with Step * Descent = Fall
   --  lowers the objective by at least Fall - Slack.Dual / 2 * Fall ** 2,
   --  which grows to 1 / (2 * Slack.Dual) for Fall = 1 / Slack.Dual. The
   --  constraints hold as in Theorem_Unbounded. Q need not be positive
   --  semidefinite.
   procedure Theorem_QP_Unbounded
     (Model  : Quadratic_Problem;
      X, Ray : Vector;
      Slack  : Tolerances;
      Step   : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Is_Symmetric (Model.Q)
       and then Proves_Unbounded (Model, X, Ray, Slack)
       and then Step >= 0.0,
     Post   =>
       Objective_Value (Model, Along (Exact (X), Exact (Ray), Step))
         <= Objective_Value (Model, Exact (X))
              - Step * Descent (Model, X, Ray)
              + 0.5 * (Exact (Slack.Dual)
                         * (Step * Descent (Model, X, Ray))
                         * (Step * Descent (Model, X, Ray)))
       and then
       Is_Near_Feasible
         (Model.Linear, Along (Exact (X), Exact (Ray), Step),
          Exact (Slack.Primal),
          Exact (Slack.Dual) * (Step * Descent (Model, X, Ray)));

   ---------------------------------------
   -- For the code that computes bounds --
   ---------------------------------------

   procedure Lemma_Times_Monotonic (A, B, Factor : Real)
   with
     Global => null,
     Pre    => A <= B and then Factor >= 0.0,
     Post   => A * Factor <= B * Factor and then Factor * A <= Factor * B;

   --  Factor times an approximate value
   procedure Lemma_Scaled_Distance (Factor, Value, Near, Distance : Real)
   with
     Global => null,
     Pre    => abs (Value - Near) <= Distance,
     Post   => abs (Factor * Value - Factor * Near)
       <= abs Factor * Distance;

   --  Bound_Term of an approximate factor: the term changes at most Size
   --  times as much as the factor.
   procedure Lemma_Bound_Term_Lipschitz
     (D, Near, Distance : Real; Lower, Upper : Bound_Float; Size : Real)
   with
     Global => null,
     Pre    => abs (D - Near) <= Distance
       and then Size >= 0.0
       and then (if Has_Lower (Lower) then abs Exact (Lower) <= Size)
       and then (if Has_Upper (Upper) then abs Exact (Upper) <= Size),
     Post   => abs (Bound_Term (D, Lower, Upper)
                      - Bound_Term (Near, Lower, Upper))
       <= Distance * Size;

end Optimization.Spec.Lemmas;
