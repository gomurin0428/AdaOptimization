pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  Proof only: no build generates code for these lemmas, and only ignored
--  code calls them.
pragma Assertion_Policy (Ghost => Ignore);

--  Theorems about Optimization.Spec: why its certificates prove what they
--  claim about every point, not only about those that a solver saw.
package Optimization.Spec.Lemmas
  with Ghost, SPARK_Mode, Always_Terminates
is
   ---------------------
   -- Linear programs --
   ---------------------

   --  Weak duality. No point that satisfies the constraints within Primal has
   --  a smaller value of C * X than Dual_Value, but for what the bounds give
   --  way by Primal, and for rounding errors: Rounding times the products that
   --  the proof adds up in the columns of variables that lack a bound. For an
   --  exactly feasible point, with bounds on every variable or with exact
   --  signs, the bound holds as it stands.
   procedure Lemma_Weak_Duality
     (Model : Dense_Problem; C, S, Y, X : Real_Vector; Primal, Rounding : Real)
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Is_Point (Model, S)
       and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X)
       and then Are_Sizes (S)
       and then Primal >= 0.0 and then Rounding >= 0.0
       and then Is_Feasible (Model, X, Primal)
       and then Signs_Agree (Model, C, S, Y, Rounding),
     Post   => Dot (C, X, Model.Num_Vars)
       >= Dual_Value (Model, C, Y)
            - Primal * Dual_Give (Model, C, Y)
            - Rounding * Loose_Size (Model, S, Y, X, Model.Num_Vars);

   --  If every variable has two bounds, Loose_Size is zero, and the theorems
   --  below hold without it.
   procedure Lemma_Nothing_Loose (Model : Dense_Problem; S, Y, X : Real_Vector)
   with
     Global => null,
     Pre    => Is_Point (Model, S) and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X),
     Post   =>
       (if Has_All_Bounds (Model)
        then Loose_Size (Model, S, Y, X, Model.Num_Vars) = 0.0);

   --  An answer that Proves_Optimal is optimal: no feasible point Other has
   --  a better objective value than Answer.Dual_Bound, which is within the
   --  gap of Answer.Objective. If a variable lacks a bound, a point would
   --  need products whose sum is Tolerance.Rounding times as large as they
   --  are to be an exception.
   procedure Theorem_Optimal
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer)
       and then Proves_Optimal (Model, Answer, Tolerance)
       and then Is_Point (Model, Other)
       and then Is_Feasible (Model, Other, 0.0),
     Post   => Dot (Min_Cost (Model), Other, Model.Num_Vars)
       >= Oriented (Model.Sense, Answer.Dual_Bound)
            - Exact (Tolerance.Rounding)
                * Loose_Size
                    (Model, Sizes (Min_Cost (Model)),
                     Oriented (Model.Sense, Answer.Row_Dual), Other,
                     Model.Num_Vars)
       and then
       (if Has_All_Bounds (Model)
        then Dot (Min_Cost (Model), Other, Model.Num_Vars)
          >= Oriented (Model.Sense, Answer.Dual_Bound));

   --  A model that Farkas Proves_Infeasible has no point that satisfies the
   --  constraints within Tolerance.Primal. If a variable lacks a bound, the
   --  same holds but for points with such products.
   procedure Theorem_Infeasible
     (Model     : Dense_Problem;
      Farkas    : Vector;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows
       and then Proves_Infeasible (Model, Farkas, Tolerance)
       and then Is_Point (Model, Other),
     Post   =>
       (if Is_Feasible (Model, Other, Exact (Tolerance.Primal))
        then Exact (Tolerance.Rounding)
               * Loose_Size
                   (Model, No_Cost (Model), Oriented (Minimize, Farkas),
                    Other, Model.Num_Vars)
               > 0.0)
       and then
       (if Is_Feasible (Model, Other, 0.0)
        then Exact (Tolerance.Rounding)
               * Loose_Size
                   (Model, No_Cost (Model), Oriented (Minimize, Farkas),
                    Other, Model.Num_Vars)
               > Exact (Tolerance.Primal) * Contradiction_Give (Model, Farkas))
       and then
       (if Has_All_Bounds (Model)
        then not Is_Feasible (Model, Other, Exact (Tolerance.Primal)));

   --  If the bounds of the variables keep a row out of its own, no point
   --  satisfies the constraints.
   procedure Theorem_Out_Of_Reach
     (Model : Dense_Problem; I : Index; X : Real_Vector)
   with
     Global => null,
     Pre    => I <= Model.Num_Rows
       and then Is_Out_Of_Reach (Model, I)
       and then Is_Point (Model, X),
     Post   => not Is_Feasible (Model, X, 0.0);

   --  X + Step * Ray
   function Along (X, Ray : Real_Vector; Step : Real) return Real_Vector is
     ([for J in X'Range => X (J) + Step * Ray (J)])
   with
     Global => null,
     Pre    => X'First = 1 and then Ray'First = 1 and then X'Last = Ray'Last,
     Post   => Along'Result'First = 1 and then Along'Result'Last = X'Last
       and then (for all J in X'Range =>
                   Along'Result (J) = X (J) + Step * Ray (J));

   --  Lower <= Value <= Upper within Tolerance, give or take Drift more
   function Is_Near
     (Value : Real; Lower, Upper : Bound_Float; Tolerance, Drift : Real)
      return Boolean
   is
     ((if Has_Lower (Lower)
       then Value >= Lower_Limit (Lower, Tolerance) - Drift)
      and then
      (if Has_Upper (Upper)
       then Value <= Upper_Limit (Upper, Tolerance) + Drift))
   with Global => null;

   --  P satisfies the constraints within Tolerance, the rows give or take
   --  Drift times the size of the products of Ray in them more.
   function Is_Near_Feasible
     (Model : Dense_Problem; P, Ray : Real_Vector; Tolerance, Drift : Real)
      return Boolean
   is
     ((for all J in 1 .. Model.Num_Vars =>
         Within (P (J), Model.Lower (J), Model.Upper (J), Tolerance))
      and then
      (for all I in 1 .. Model.Num_Rows =>
         Is_Near
           (Row_Product (Model.A, I, P, Model.Num_Vars),
            Model.Row_Min (I), Model.Row_Max (I), Tolerance,
            Drift * Row_Size (Model.A, I, Ray, Model.Num_Vars))))
   with
     Global => null,
     Pre    => Is_Point (Model, P) and then Is_Point (Model, Ray);

   --  Along a ray that Proves_Unbounded, a step of any size improves the
   --  objective by Step * Descent, keeps the variables within their bounds
   --  and moves the rows by no more than rounding errors: Tolerance.Rounding
   --  times the products that cancel each other in them.
   procedure Theorem_Unbounded
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Proves_Unbounded (Model, X, Ray, Tolerance)
       and then Step >= 0.0,
     Post   =>
       Dot (Min_Cost (Model), Along (Exact (X), Exact (Ray), Step),
            Model.Num_Vars)
         = Dot (Min_Cost (Model), Exact (X), Model.Num_Vars)
             - Step * Descent (Model, Ray)
       and then Descent (Model, Ray) > 0.0
       and then
       Is_Near_Feasible
         (Model, Along (Exact (X), Exact (Ray), Step), Exact (Ray),
          Exact (Tolerance.Primal), Step * Exact (Tolerance.Rounding));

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
   --  feasible point Other has a better one than Answer.Dual_Bound, but for
   --  rounding errors as in Theorem_Optimal. Convexity is needed only between
   --  the two points: the objective does not curve down from Answer.X to
   --  Other.
   procedure Theorem_QP_Optimal
     (Model     : Quadratic_Problem;
      Answer    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Answer)
       and then Proves_Optimal (Model, Answer, Tolerance)
       and then Is_Point (Model.Linear, Other)
       and then Is_Feasible (Model.Linear, Other, 0.0)
       and then Curvature
                  (Model, Difference (Other, Exact (Answer.X))) >= 0.0,
     Post   => Objective_Value (Model, Other)
       >= Exact (Answer.Dual_Bound)
            - Exact (Tolerance.Rounding)
                * Loose_Size
                    (Model.Linear, Gradient_Size (Model, Exact (Answer.X)),
                     Oriented (Minimize, Answer.Row_Dual), Other,
                     Model.Num_Vars)
       and then
       (if Has_All_Bounds (Model.Linear)
        then Objective_Value (Model, Other) >= Exact (Answer.Dual_Bound));

   --  Along a ray that Proves_Unbounded, a step lowers the objective by at
   --  least Step * Descent, but for rounding errors: Tolerance.Rounding / 2 *
   --  Step ** 2 times the products that cancel each other in the curvature.
   --  The constraints hold as in Theorem_Unbounded. Q need not be positive
   --  semidefinite.
   procedure Theorem_QP_Unbounded
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Proves_Unbounded (Model, X, Ray, Tolerance)
       and then Step >= 0.0,
     Post   =>
       Objective_Value (Model, Along (Exact (X), Exact (Ray), Step))
         <= Objective_Value (Model, Exact (X))
              - Step * Descent (Model, X, Ray)
              + 0.5 * (Step
                         * (Step
                              * (Exact (Tolerance.Rounding)
                                   * Bilinear_Size
                                       (Model.Q, Exact (Ray), Exact (Ray),
                                        Model.Num_Vars))))
       and then Descent (Model, X, Ray) > 0.0
       and then
       Is_Near_Feasible
         (Model.Linear, Along (Exact (X), Exact (Ray), Step), Exact (Ray),
          Exact (Tolerance.Primal), Step * Exact (Tolerance.Rounding));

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

   --  Sign_Agrees and Is_Still for a value of which only Mid is known, within
   --  Rad of it, and of the size of its terms only a part of it, Low
   procedure Lemma_Sign_Agrees
     (Value, Mid, Rad, Low, Size, Tolerance : Real; Lower, Upper : Bound_Float)
   with
     Global => null,
     Pre    => abs (Value - Mid) <= Rad
       and then Low <= Size and then Tolerance >= 0.0
       and then (if not Has_Lower (Lower) then Mid + Rad <= Tolerance * Low)
       and then
         (if not Has_Upper (Upper) then Mid - Rad >= 0.0 - Tolerance * Low),
     Post   => Sign_Agrees (Value, Lower, Upper, Tolerance * Size);

   procedure Lemma_Is_Still
     (Value, Mid, Rad, Low, Size, Tolerance : Real; Lower, Upper : Bound_Float)
   with
     Global => null,
     Pre    => abs (Value - Mid) <= Rad
       and then Low <= Size and then Tolerance >= 0.0
       and then (if Has_Lower (Lower) then Mid - Rad >= 0.0 - Tolerance * Low)
       and then (if Has_Upper (Upper) then Mid + Rad <= Tolerance * Low),
     Post   => Is_Still (Value, Lower, Upper, Tolerance * Size);

   --  Bound_Term of an approximate factor: the term changes at most Size
   --  times as much as the factor. Size need not be that of a bound which
   --  counts only for factors of a sign that none within Distance has.
   procedure Lemma_Bound_Term_Lipschitz
     (D, Near, Distance : Real; Lower, Upper : Bound_Float; Size : Real)
   with
     Global => null,
     Pre    => abs (D - Near) <= Distance
       and then Size >= 0.0
       and then
         (if Has_Lower (Lower) and then Near + Distance > 0.0
          then abs Exact (Lower) <= Size)
       and then
         (if Has_Upper (Upper) and then Near - Distance < 0.0
          then abs Exact (Upper) <= Size),
     Post   => abs (Bound_Term (D, Lower, Upper)
                      - Bound_Term (Near, Lower, Upper))
       <= Distance * Size;

   --  The same for Give
   procedure Lemma_Give_Lipschitz
     (D, Near, Distance : Real; Lower, Upper : Bound_Float; Size : Real)
   with
     Global => null,
     Pre    => abs (D - Near) <= Distance
       and then Size >= 0.0
       and then
         (if Has_Lower (Lower) and then Near + Distance > 0.0
          then Size_Of (Lower) <= Size)
       and then
         (if Has_Upper (Upper) and then Near - Distance < 0.0
          then Size_Of (Upper) <= Size),
     Post   => abs (Give (D, Lower, Upper) - Give (Near, Lower, Upper))
       <= Distance * Size;

end Optimization.Spec.Lemmas;
