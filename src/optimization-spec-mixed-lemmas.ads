pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  Proof only: no build generates code for these lemmas, and only ignored
--  code calls them.
pragma Assertion_Policy (Ghost => Ignore);

--  Theorems about Optimization.Spec.Mixed, each for one solution, and what
--  the search of Optimization.MIP needs for its proof
package Optimization.Spec.Mixed.Lemmas
  with Ghost, SPARK_Mode, Always_Terminates
is

   ------------------------------------
   -- Whole numbers and their floats --
   ------------------------------------

   --  A whole number is no smaller than X rounded up, if it is no smaller
   --  than X, and no larger than X rounded down, if it is no larger than X.
   procedure Lemma_Round (X : Long_Float; N : Valid_Big_Integer)
   with
     Global => null,
     Post   =>
       (if To_Big_Real (N) >= Exact (X)
        then To_Big_Real (N) >= Exact (Long_Float'Ceiling (X)))
       and then
       (if To_Big_Real (N) <= Exact (X)
        then To_Big_Real (N) <= Exact (Long_Float'Floor (X)));

   --  No whole number is between Split and the next one.
   procedure Lemma_Split (Split : Long_Float; N : Valid_Big_Integer)
   with
     Global => null,
     Pre    => abs Split <= Max_Integer and then Is_Whole (Split),
     Post   => To_Big_Real (N) <= Exact (Split)
       or else To_Big_Real (N) >= Exact (Split + 1.0);

   -----------------------------
   -- The value of a solution --
   -----------------------------

   --  If all costs are whole numbers, and zero for the other variables, the
   --  value is one, too: a bound for it can be rounded up.
   procedure Theorem_Whole_Value
     (Model : Mixed_Problem; P : Point; Bound : Finite_Float)
   with
     Global => null,
     Pre    => Is_Solution (Model, P)
       and then
       (for all J in 1 .. Model.Num_Vars =>
          (if Model.Is_Integer (J) then Is_Whole (Model.Linear.Cost (J))
           else Model.Linear.Cost (J) = 0.0))
       and then Value_Of (Model, P) >= Exact (Bound),
     Post   => Value_Of (Model, P) >= Exact (Long_Float'Ceiling (Bound));

   --  Bounds of the variables bound the value: no search needs a lower start.
   procedure Lemma_Least_Value (Model : Mixed_Problem; P : Point)
   with
     Global => null,
     Pre    => Has_All_Bounds (Model.Linear) and then Is_Solution (Model, P),
     Post   => Value_Of (Model, P) >= Exact (Finite_Float'First);

   -----------
   -- Nodes --
   -----------

   --  What a verified answer to the linear program of a node says about a
   --  point X that satisfies the constraints and is within the node: the
   --  dual bound holds for it. If there is such a point, the node is not
   --  empty; and with bounds for every variable, no objective is unbounded.
   procedure Theorem_Node
     (Linear, Node : Dense_Problem;
      Answer       : Solution;
      Slack        : Tolerances;
      X            : Real_Vector)
   with
     Global => null,
     Pre    => Is_Node_Of (Linear, Node)
       and then Same_Shape (Node, Answer)
       and then Has_All_Bounds (Node)
       and then Is_Point (Linear, X)
       and then Is_Feasible (Linear, X, 0.0)
       and then Is_In_Box (Node.Lower, Node.Upper, X),
     Post   =>
       (if Proves_Optimal (Node, Answer, Slack)
        then Dot (Min_Cost (Linear), X, Linear.Num_Vars)
               >= Oriented (Linear.Sense, Answer.Dual_Bound))
       and then not Proves_Infeasible (Node, Answer.Farkas, Slack);

   procedure Theorem_No_Ray
     (Node : Dense_Problem; X, Ray : Vector; Slack : Tolerances)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Node.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Node.Num_Vars,
     Post   =>
       (if Has_All_Bounds (Node)
        then not Proves_Unbounded (Node, X, Ray, Slack));

   -------------------------
   -- Every point at once --
   -------------------------

   --  The search calls these for any program. What they say is about those
   --  whose variables all have two bounds.

   --  Bounds that are rounded to whole numbers, for the variables that must
   --  be one, still hold for every solution.
   procedure Theorem_Rounded_Box
     (Model : Mixed_Problem; Low, High : Bound_Vector)
   with
     Global => null,
     Pre    => Low'First = 1 and then Low'Last = Model.Num_Vars
       and then High'First = 1 and then High'Last = Model.Num_Vars
       and then
       (for all J in 1 .. Model.Num_Vars =>
          (if Model.Is_Integer (J)
           then Low (J) = Long_Float'Ceiling (Model.Linear.Lower (J))
             and then High (J) = Long_Float'Floor (Model.Linear.Upper (J))
           else Low (J) = Model.Linear.Lower (J)
             and then High (J) = Model.Linear.Upper (J))),
     Post   =>
       (if Has_All_Bounds (Model.Linear)
        then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P)
              then Is_In_Box (Low, High, P.X)
                and then
                Value_Of (Model, P) >= Exact (Finite_Float'First))));

   --  The dual bound of a verified answer holds for every solution that is
   --  in the node.
   procedure Theorem_Node_Bound
     (Model  : Mixed_Problem;
      Node   : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances)
   with
     Global => null,
     Pre    => Node.Num_Vars = Model.Num_Vars
       and then Same_Shape (Node, Answer),
     Post   =>
       (if Is_Node_Of (Model.Linear, Node)
          and then Has_All_Bounds (Node)
          and then Proves_Optimal (Node, Answer, Slack)
        then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P)
                and then Is_In_Box (Node.Lower, Node.Upper, P.X)
              then Value_Of (Model, P)
                     >= Oriented (Model.Linear.Sense, Answer.Dual_Bound))));

   --  If all values are whole numbers, a bound can be rounded up.
   procedure Theorem_Whole_Bound
     (Model : Mixed_Problem; Low, High : Bound_Vector; Bound : Finite_Float)
   with
     Global => null,
     Pre    => Low'First = 1 and then Low'Last = Model.Num_Vars
       and then High'First = 1 and then High'Last = Model.Num_Vars,
     Post   =>
       (if (for all J in 1 .. Model.Num_Vars =>
              (if Model.Is_Integer (J) then Is_Whole (Model.Linear.Cost (J))
               else Model.Linear.Cost (J) = 0.0))
          and then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P) and then Is_In_Box (Low, High, P.X)
              then Value_Of (Model, P) >= Exact (Bound)))
        then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P) and then Is_In_Box (Low, High, P.X)
              then Value_Of (Model, P)
                     >= Exact (Long_Float'Ceiling (Bound)))));

   --  No solution is in a node that a verified proof says is empty.
   procedure Theorem_Empty_Node
     (Model  : Mixed_Problem;
      Node   : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances)
   with
     Global => null,
     Pre    => Node.Num_Vars = Model.Num_Vars
       and then Same_Shape (Node, Answer),
     Post   =>
       (if Is_Node_Of (Model.Linear, Node)
          and then Has_All_Bounds (Node)
          and then Proves_Infeasible (Node, Answer.Farkas, Slack)
        then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P)
              then not Is_In_Box (Node.Lower, Node.Upper, P.X))));

   --  The two halves of a node together hold every solution that it held.
   procedure Theorem_Split
     (Model : Mixed_Problem; J : Index; Split : Finite_Float)
   with
     Global => null,
     Pre    => J <= Model.Num_Vars and then Model.Is_Integer (J)
       and then abs Split <= Max_Integer and then Is_Whole (Split),
     Post   =>
       (for all P in Every_Point =>
          (if Is_Solution (Model, P)
           then P.X (J) <= Exact (Split)
             or else P.X (J) >= Exact (Split + 1.0)));

end Optimization.Spec.Mixed.Lemmas;
