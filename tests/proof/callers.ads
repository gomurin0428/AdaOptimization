pragma Ada_2022;

--  Proof only: no build compiles this package.
pragma Assertion_Policy (Ghost => Ignore);

with Optimization.Flow;
with Optimization.LP;
with Optimization.MIP;
with Optimization.QP;
with Optimization.Sparse;
with Optimization.Spec.Flow;
with Optimization.Spec.Lemmas;
with Optimization.Spec.Mixed.Lemmas;
with Optimization.Types;

--  Whether the contracts of the library promise enough: a test that GNATprove
--  runs. Each procedure here is a caller of an operation, and says in its
--  postcondition what the answer means for the problem itself. The proof has
--  nothing but the contract of the operation and the theorems to go by, so it
--  fails if a contract says less than it should, also where nothing in the
--  library needs that contract.
--
--  Other is a point (or an assignment, or a flow) that the caller compares
--  with the answer. It can be any, so what is proved for it holds for all.
package Callers
  with Ghost, SPARK_Mode, Always_Terminates
is
   use Optimization;
   use Optimization.Spec;
   use Optimization.Spec.Lemmas;
   use Optimization.Types;
   use type Spec.Real;
   use type Spec.Flow.Integer_Value;

   ---------------------
   -- Linear programs --
   ---------------------

   --  The exact objective value of X, with the sign changed for a
   --  maximization: less is better.
   function Value_Of (Model : Dense_Problem; X : Real_Vector) return Real is
     (Dot (Min_Cost (Model), X, Model.Num_Vars))
   with
     Global => null,
     Pre    => Is_Point (Model, X);

   --  What the rounding errors in the columns of variables that lack a bound
   --  leave open (docs/formulations.md): nothing if each has two bounds. S
   --  has the sizes of the costs, Y the multipliers of the rows.
   function Leeway
     (Model : Dense_Problem; S, Y, X : Real_Vector; Rounding : Tolerance_Value)
      return Real
   is
     (if Has_All_Bounds (Model) then 0.0
      else Exact (Rounding) * Loose_Size (Model, S, Y, X, Model.Num_Vars))
   with
     Global => null,
     Pre    => Is_Point (Model, S) and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X);

   --  X satisfies the constraints, and Other is no better but for the gap:
   --  once for the rounded Objective, once for its distance from the bound.
   function Is_Best
     (Model     : Dense_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector) return Boolean
   is
     (Is_Feasible (Model, Exact (Result.X), Exact (Tolerance.Primal))
      and then
      (if Is_Feasible (Model, Other, 0.0)
       then Value_Of (Model, Exact (Result.X))
         <= Value_Of (Model, Other)
              + 2.0 * Relative (Tolerance.Gap, Result.Objective)
              + Leeway
                  (Model, Sizes (Min_Cost (Model)),
                   Oriented (Model.Sense, Result.Row_Dual), Other,
                   Tolerance.Rounding)))
   with
     Global => null,
     Pre    => Same_Shape (Model, Result) and then Is_Point (Model, Other);

   --  X satisfies the constraints and has this objective value. Dual_Bound
   --  does not claim anything.
   function Is_Found
     (Model : Dense_Problem; Result : Solution; Tolerance : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model, Exact (Result.X), Exact (Tolerance.Primal))
      and then
      abs (Value_Of (Model, Exact (Result.X))
             - Oriented (Model.Sense, Result.Objective))
        <= Relative (Tolerance.Gap, Result.Objective)
      and then Result.Dual_Bound = Unknown_Bound (Model.Sense))
   with
     Global => null,
     Pre    => Same_Shape (Model, Result);

   --  Other does not satisfy the constraints, not even within
   --  Tolerance.Primal.
   function Is_Excluded
     (Model     : Dense_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector) return Boolean
   is
     (if Is_Feasible (Model, Other, Exact (Tolerance.Primal))
      then Leeway
             (Model, No_Cost (Model), Oriented (Minimize, Result.Farkas),
              Other, Tolerance.Rounding) > 0.0)
   with
     Global => null,
     Pre    => Same_Shape (Model, Result) and then Is_Point (Model, Other);

   --  Goal is a value that a point Step along the ray from X reaches or
   --  beats. That point satisfies the constraints as well as X does, but for
   --  rounding errors in the rows.
   function Is_Reached
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Goal      : Real;
      Step      : Real) return Boolean
   is
     (Step >= 0.0
      and then
      Value_Of (Model, Along (Exact (X), Exact (Ray), Step)) <= Goal
      and then
      Is_Near_Feasible
        (Model, Along (Exact (X), Exact (Ray), Step), Exact (Ray),
         Exact (Tolerance.Primal), Step * Exact (Tolerance.Rounding)))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   --  In parts of Max_Iterations pivots. An application would look at a clock
   --  between them; here, Max_Parts says how many of them there is time for.
   procedure Solve_LP
     (Model          : Dense_Problem;
      Work           : in out LP.Workspace;
      Result         : out Solution;
      Max_Iterations : Natural;
      Max_Parts      : Positive;
      Tolerance      : Tolerances;
      Is_Warm        : Boolean;
      Other          : Real_Vector;
      Goal           : Real;
      Step           : out Real)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then Result.Num_Rows = Model.Num_Rows
       and then Is_Point (Model, Other),
     Post   => Result.Iterations <= Max_Iterations
       and then LP.Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit)
       and then
       (case Result.Status is
          when Optimal_Verified    =>
            Is_Best (Model, Result, Tolerance, Other),
          when Infeasible_Verified =>
            Is_Excluded (Model, Result, Tolerance, Other),
          when Unbounded_Verified  =>
            Is_Reached (Model, Result.X, Result.Ray, Tolerance, Goal, Step),
          when Feasible_Suboptimal => Is_Found (Model, Result, Tolerance),
          when Invalid_Model       => not Is_Valid (Model),
          when Iteration_Limit | Numerical_Difficulties => True,
          when Nonconvex_Objective => False);

   --  The same for an answer from anywhere else, which Certify completes and
   --  checks
   procedure Certify_LP
     (Model     : Dense_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model, Answer) and then Is_Point (Model, Other),
     Post   =>
       (if Answer.Status = Optimal_Verified
        then Is_Best (Model, Answer, Tolerance, Other)
        else Answer.Status = Numerical_Difficulties)
       and then Answer.Iterations = Answer.Iterations'Old;

   --  Multipliers of the rows, from anywhere, and the bound that they prove
   procedure Bound_LP
     (Model     : Dense_Problem;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Row_Dual'First = 1 and then Row_Dual'Last = Model.Num_Rows
       and then Is_Point (Model, Other),
     Post   =>
       (if Proved and then Is_Feasible (Model, Other, 0.0)
        then Oriented (Model.Sense, Bound)
          <= Value_Of (Model, Other)
               + Leeway
                   (Model, Sizes (Min_Cost (Model)),
                    Oriented (Model.Sense, Row_Dual), Other, Tolerance));

   --  The single checks: X satisfies the constraints, Objective is its value,
   --  and Bound is close to that.
   procedure Check_LP
     (Model            : Dense_Problem;
      X                : Vector;
      Objective, Bound : Finite_Float;
      Tolerance        : Tolerance_Value;
      Good             : out Boolean)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   =>
       (if Good
        then Is_Feasible (Model, Exact (X), Exact (Tolerance))
          and then
          abs (Value_Of (Model, Exact (X)) - Oriented (Model.Sense, Bound))
            <= 2.0 * Relative (Tolerance, Objective));

   ------------------------
   -- Quadratic programs --
   ------------------------

   --  As for a linear program, if the objective does not curve down between X
   --  and Other. It does nowhere if Q is positive semidefinite.
   function Is_Best
     (Model     : Quadratic_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector) return Boolean
   is
     (Is_Feasible (Model.Linear, Exact (Result.X), Exact (Tolerance.Primal))
      and then
      (if Is_Feasible (Model.Linear, Other, 0.0)
         and then
           Curvature (Model, Difference (Other, Exact (Result.X))) >= 0.0
       then Objective_Value (Model, Exact (Result.X))
         <= Objective_Value (Model, Other)
              + 2.0 * Relative (Tolerance.Gap, Result.Objective)
              + Leeway
                  (Model.Linear, Gradient_Size (Model, Exact (Result.X)),
                   Oriented (Minimize, Result.Row_Dual), Other,
                   Tolerance.Rounding)))
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Result)
       and then Is_Point (Model.Linear, Other);

   --  As for linear programs
   function Is_Found
     (Model : Quadratic_Problem; Result : Solution; Tolerance : Tolerances)
      return Boolean
   is
     (Is_Feasible (Model.Linear, Exact (Result.X), Exact (Tolerance.Primal))
      and then
      abs (Objective_Value (Model, Exact (Result.X))
             - Exact (Result.Objective))
        <= Relative (Tolerance.Gap, Result.Objective)
      and then Result.Dual_Bound = Unknown_Bound (Model.Linear.Sense))
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Result);

   --  A step along the ray lowers the objective at a positive rate, and the
   --  curvature takes away no more than rounding errors do.
   function Is_Better
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real) return Boolean
   is
     (Descent (Model, X, Ray) > 0.0
      and then
      Objective_Value (Model, Along (Exact (X), Exact (Ray), Step))
        <= Objective_Value (Model, Exact (X))
             - Step * Descent (Model, X, Ray)
             + 0.5 * (Step
                        * (Step
                             * (Exact (Tolerance.Rounding)
                                  * Bilinear_Size
                                      (Model.Q, Exact (Ray), Exact (Ray),
                                       Model.Num_Vars))))
      and then
      Is_Near_Feasible
        (Model.Linear, Along (Exact (X), Exact (Ray), Step), Exact (Ray),
         Exact (Tolerance.Primal), Step * Exact (Tolerance.Rounding)))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars;

   procedure Solve_QP
     (Model          : Quadratic_Problem;
      Work           : in out QP.Workspace;
      Result         : out Solution;
      Max_Iterations : Natural;
      Max_Parts      : Positive;
      Tolerance      : Tolerances;
      Is_Warm        : Boolean;
      Other          : Real_Vector;
      Step           : Real)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then Result.Num_Rows = Model.Num_Rows
       and then Is_Point (Model.Linear, Other)
       and then Step >= 0.0,
     Post   => Result.Iterations <= Max_Iterations
       and then QP.Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit)
       and then
       (case Result.Status is
          when Optimal_Verified    =>
            Is_Best (Model, Result, Tolerance, Other),
          when Infeasible_Verified =>
            Is_Excluded (Model.Linear, Result, Tolerance, Other),
          when Unbounded_Verified  =>
            Is_Better (Model, Result.X, Result.Ray, Tolerance, Step),
          when Nonconvex_Objective =>
            Curvature (Model, Exact (Result.Ray)) < 0.0,
          when Feasible_Suboptimal => Is_Found (Model, Result, Tolerance),
          when Invalid_Model       => not Is_Valid (Model),
          when Iteration_Limit | Numerical_Difficulties => True);

   procedure Certify_QP
     (Model     : Quadratic_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Answer)
       and then Is_Point (Model.Linear, Other),
     Post   =>
       (if Answer.Status = Optimal_Verified
        then Is_Best (Model, Answer, Tolerance, Other)
        else Answer.Status = Numerical_Difficulties)
       and then Answer.Iterations = Answer.Iterations'Old;

   procedure Bound_QP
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
        then Exact (Bound)
          <= Tangent_Bound
               (Model, Exact (X), Oriented (Minimize, Row_Dual))
          and then
          Signs_Agree
            (Model.Linear, Gradient (Model, Exact (X)),
             Gradient_Size (Model, Exact (X)),
             Oriented (Minimize, Row_Dual), Exact (Tolerance)));

   procedure Check_QP
     (Model     : Quadratic_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerance_Value;
      Good      : out Boolean)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars,
     Post   =>
       (if Good
        then abs (Objective_Value (Model, Exact (X)) - Exact (Objective))
               <= Relative (Tolerance, Objective));

   ----------------------------
   -- Mixed-integer programs --
   ----------------------------

   --  X has whole numbers where it has to, satisfies the constraints, and
   --  has this objective value.
   function Is_Found
     (Model : Mixed_Problem; Result : Mixed_Solution; Tolerance : Tolerances)
      return Boolean
   is
     (Has_Whole_Numbers (Model, Result.X)
      and then
      Is_Feasible (Model.Linear, Exact (Result.X), Exact (Tolerance.Primal))
      and then
      abs (Value_Of (Model.Linear, Exact (Result.X))
             - Oriented (Model.Linear.Sense, Result.Objective))
        <= Relative (Tolerance.Gap, Result.Objective))
   with
     Global => null,
     Pre    => Result.Num_Vars = Model.Num_Vars;

   --  What Result says about Other, a point that satisfies the constraints
   --  and has whole numbers where it must: it is not better than Dual_Bound,
   --  and so than an optimal X but for the gap, and there is none if the
   --  program is infeasible.
   function Has_None_Better
     (Model     : Mixed_Problem;
      Result    : Mixed_Solution;
      Tolerance : Tolerances;
      Other     : Mixed.Point) return Boolean
   is
     (if Mixed.Is_Solution (Model, Other)
      then
        (case Result.Status is
           when Optimal_Verified    =>
             Value_Of (Model.Linear, Exact (Result.X))
               <= Value_Of (Model.Linear, Other.X)
                    + 2.0 * Relative (Tolerance.Gap, Result.Objective),
           when Feasible_Suboptimal =>
             Oriented (Model.Linear.Sense, Result.Dual_Bound)
               <= Value_Of (Model.Linear, Other.X),
           when Infeasible_Verified => False,
           when others              => True))
   with
     Global => null,
     Pre    => Result.Num_Vars = Model.Num_Vars;

   --  However many parts the search is made in, Dual_Bound is right after
   --  each of them.
   procedure Solve_MIP
     (Model          : Mixed_Problem;
      Work           : in out MIP.Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural;
      Max_Iterations : Natural;
      Max_Parts      : Positive;
      Tolerance      : Tolerances;
      Other          : Mixed.Point;
      Goal           : Real;
      Step           : out Real)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars,
     Post   => Result.Nodes <= Max_Solves
       and then Result.Iterations <= Max_Iterations
       and then
       (if MIP.Is_Stopped (Work)
        then Result.Status in Feasible_Suboptimal | Iteration_Limit)
       and then
       (if Has_All_Bounds (Model.Linear)
        then Has_None_Better (Model, Result, Tolerance, Other))
       and then
       (case Result.Status is
          when Optimal_Verified    =>
            Is_Found (Model, Result, Tolerance)
            and then
            abs (Value_Of (Model.Linear, Exact (Result.X))
                   - Oriented (Model.Linear.Sense, Result.Dual_Bound))
              <= 2.0 * Relative (Tolerance.Gap, Result.Objective),
          when Feasible_Suboptimal => Is_Found (Model, Result, Tolerance),
          when Unbounded_Verified  =>
            Has_Whole_Numbers (Model, Result.X)
            and then
            Is_Reached
              (Model.Linear, Result.X, Result.Ray, Tolerance, Goal, Step),
          when Invalid_Model       => not Is_Valid (Model),
          when Infeasible_Verified | Iteration_Limit
             | Numerical_Difficulties => True,
          when Nonconvex_Objective => False);

   --  The numbers in row I are so small that the tolerances for it do not add
   --  up to one.
   function Is_Small_Row
     (Model     : Mixed_Problem;
      X         : Vector;
      I         : Index;
      Tolerance : Tolerances) return Boolean
   is
     ((if Has_Lower (Model.Linear.Row_Min (I))
       then Exact (Tolerance.Rounding)
         * (Row_Size (Model.Linear.A, I, Exact (X), Model.Num_Vars)
            + abs Exact (Model.Linear.Row_Min (I))) < 0.9)
      and then
      (if Has_Upper (Model.Linear.Row_Max (I))
       then Exact (Tolerance.Rounding)
         * (Row_Size (Model.Linear.A, I, Exact (X), Model.Num_Vars)
            + abs Exact (Model.Linear.Row_Max (I))) < 0.9))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then I <= Model.Num_Rows;

   --  A row of whole numbers, such as the limit of a knapsack, holds without
   --  any tolerance.
   procedure Keep_Row
     (Model     : Mixed_Problem;
      Work      : in out MIP.Workspace;
      Result    : out Mixed_Solution;
      Tolerance : Tolerances;
      I         : Index)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then Is_Valid (Model)
       and then I <= Model.Num_Rows
       and then Is_Whole_Row (Model, I)
       and then
         (for all J in 1 .. Model.Num_Vars => Is_Whole (Model.Linear.A (I, J)))
       and then
         (if Has_Lower (Model.Linear.Row_Min (I))
          then Is_Whole (Model.Linear.Row_Min (I)))
       and then
         (if Has_Upper (Model.Linear.Row_Max (I))
          then Is_Whole (Model.Linear.Row_Max (I))),
     Post   =>
       (if Result.Status in Optimal_Verified | Feasible_Suboptimal
          and then Is_Small_Row (Model, Result.X, I, Tolerance)
        then Within
          (Row_Product (Model.Linear.A, I, Exact (Result.X), Model.Num_Vars),
           Model.Linear.Row_Min (I), Model.Linear.Row_Max (I), 0.0));

   -----------------
   -- Assignments --
   -----------------

   procedure Assign
     (Cost   : Cost_Matrix;
      Work   : out Optimization.Flow.Assignment_Workspace;
      Answer : out Assignment;
      Other  : Match_Vector)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Cost'Last (1) = Answer.Num_Rows
       and then Cost'Last (2) = Answer.Num_Cols
       and then Answer.Num_Rows <= Answer.Num_Cols
       and then Work.Num_Cols = Answer.Num_Cols
       and then Other'First = 1 and then Other'Last = Answer.Num_Rows
       and then Spec.Flow.Is_Assignment (Other, Answer.Num_Cols),
     Post   => Spec.Flow.Is_Assignment (Answer.Col_Of, Answer.Num_Cols)
       and then
       Spec.Flow.Assignment_Cost (Cost, Answer.Col_Of, Answer.Num_Rows)
         <= Spec.Flow.Assignment_Cost (Cost, Other, Answer.Num_Rows)
       and then
       Spec.Flow.Big (Answer.Total)
         = Spec.Flow.Assignment_Cost (Cost, Answer.Col_Of, Answer.Num_Rows);

   -------------------
   -- Network flows --
   -------------------

   --  What the status of an answer means for the flow Other
   function Is_Right
     (Net : Network; Answer : Flow_Solution; Other : Flow_Vector)
      return Boolean
   is
     (case Answer.Status is
        when Optimal_Verified    =>
          Spec.Flow.Is_Flow (Net, Answer.Flow)
          and then
          Spec.Flow.Big (Answer.Total)
            = Spec.Flow.Flow_Cost (Net, Answer.Flow, Net.Num_Arcs)
          and then
          (if Spec.Flow.Is_Flow (Net, Other)
           then Spec.Flow.Big (Answer.Total)
                  <= Spec.Flow.Flow_Cost (Net, Other, Net.Num_Arcs)),
        when Infeasible_Verified => not Spec.Flow.Is_Flow (Net, Other),
        when others              => False)
   with
     Global => null,
     Pre    => Same_Shape (Net, Answer);

   procedure Send
     (Net               : Network;
      Work              : out Optimization.Flow.Flow_Workspace;
      Answer            : out Flow_Solution;
      Max_Augmentations : Natural;
      Max_Parts         : Positive;
      Other             : Flow_Vector)
   with
     Global => null,
     Pre    => Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Answer.Num_Nodes = Net.Num_Nodes
       and then Answer.Num_Arcs = Net.Num_Arcs,
     Post   => Answer.Iterations <= Max_Augmentations
       and then Optimization.Flow.Is_Stopped (Work)
                  = (Answer.Status = Iteration_Limit)
       and then
       (if Answer.Status not in Iteration_Limit | Invalid_Model
                              | Numerical_Difficulties
        then Is_Valid (Net) and then Is_Right (Net, Answer, Other));

   procedure Check_Flow
     (Net      : Network;
      Answer   : Flow_Solution;
      Work     : out Optimization.Flow.Flow_Workspace;
      Verified : out Boolean;
      Other    : Flow_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Net, Answer)
       and then Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs,
     Post   =>
       (if Verified
        then Is_Valid (Net) and then Is_Right (Net, Answer, Other));

   --------------------------------------
   -- Problems that are given in parts --
   --------------------------------------

   --  Goods from any source I to any destination J: the arc between them,
   --  the one for what stays at I, and what the nodes supply
   procedure Ship
     (Cost           : Cost_Matrix;
      Supply, Demand : Flow_Vector;
      Net            : out Network;
      Good           : out Boolean;
      I, J           : Index;
      Go, Stay       : out Index)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Supply'First = 1 and then Demand'First = 1
       and then Cost'Last (1) in Dimension and then Cost'Last (2) in Dimension
       and then Supply'Last = Cost'Last (1)
       and then Demand'Last = Cost'Last (2)
       and then Optimization.Flow.Is_Size (Supply'Last, Demand'Last)
       and then Net.Num_Nodes =
         Optimization.Flow.Num_Nodes (Supply'Last, Demand'Last)
       and then Net.Num_Arcs =
         Optimization.Flow.Num_Arcs (Supply'Last, Demand'Last)
       and then I <= Supply'Last and then J <= Demand'Last,
     Post   => Is_Valid (Net)
       and then
       Go = Optimization.Flow.Route (Supply'Last, Demand'Last, I, J)
       and then Go <= Net.Num_Arcs
       and then Net.From (Go) = I and then Net.To (Go) = Supply'Last + J
       and then Net.Cost (Go) = Cost (I, J)
       and then Net.Capacity (Go) = Int64'Min (Supply (I), Demand (J))
       and then
       Stay = Optimization.Flow.Route
                (Supply'Last, Demand'Last, I, Demand'Last + 1)
       and then Stay <= Net.Num_Arcs
       and then Net.From (Stay) = I and then Net.To (Stay) = Net.Num_Nodes
       and then Net.Cost (Stay) = 0 and then Net.Capacity (Stay) = Supply (I)
       and then
       (if Optimization.Flow.Total_Of (Supply, Supply'Last)
             <= Spec.Flow.Big (Max_Flow)
          and then
            Optimization.Flow.Total_Of (Demand, Demand'Last)
              <= Spec.Flow.Big (Max_Flow)
        then Good
          and then Net.Supply (I) = Supply (I)
          and then Net.Supply (Supply'Last + J) = -Demand (J)
          and then
            Spec.Flow.Big (Net.Supply (Net.Num_Nodes))
              = Optimization.Flow.Total_Of (Demand, Demand'Last)
                  - Optimization.Flow.Total_Of (Supply, Supply'Last)
        else not Good);

   --  Other satisfies the constraints exactly if it takes 0 to Copies (J) of
   --  each item and no more than Capacity in all, and its value is that of
   --  the items (negative: less is better).
   procedure Pack
     (Value, Weight : Coeff_Vector;
      Copies        : Match_Vector;
      Capacity      : Coeff_Float;
      Model         : out Mixed_Problem;
      Other         : Real_Vector)
   with
     Global => null,
     Pre    => Model.Num_Rows = 1
       and then Value'First = 1 and then Value'Last = Model.Num_Vars
       and then Weight'First = 1 and then Weight'Last = Model.Num_Vars
       and then Copies'First = 1 and then Copies'Last = Model.Num_Vars
       and then Other'First = 1 and then Other'Last = Model.Num_Vars,
     Post   => (for all J in 1 .. Model.Num_Vars => Model.Is_Integer (J))
       and then
       Is_Feasible (Model.Linear, Other, 0.0) =
         ((for all J in 1 .. Model.Num_Vars =>
             Other (J) >= 0.0
             and then Other (J) <= Exact (Long_Float (Copies (J))))
          and then
          Dot (Oriented (Minimize, Weight), Other, Model.Num_Vars)
            <= Exact (Capacity))
       and then
       Value_Of (Model.Linear, Other)
         = Dot (Oriented (Maximize, Value), Other, Model.Num_Vars);

   --  Any lot and line, and any other row I: what sending the lot there
   --  counts for in each of them
   procedure Assign_Lots
     (Cost, Load : Matrix;
      Capacity   : Coeff_Vector;
      Model      : out Mixed_Problem;
      Lot, Line  : Index;
      I          : Index;
      J          : out Index)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Load'First (1) = 1 and then Load'First (2) = 1
       and then Capacity'First = 1
       and then Cost'Last (1) in Index and then Cost'Last (2) in Index
       and then Load'Last (1) = Cost'Last (1)
       and then Load'Last (2) = Cost'Last (2)
       and then Capacity'Last = Cost'Last (2)
       and then Cost'Last (1) <= Max_Dimension / Cost'Last (2)
       and then Model.Num_Vars = Cost'Last (1) * Cost'Last (2)
       and then Model.Num_Rows = Cost'Last (1) + Cost'Last (2)
       and then Lot <= Cost'Last (1) and then Line <= Cost'Last (2)
       and then I <= Model.Num_Rows,
     Post   => J = MIP.Choice (Cost'Last (2), Lot, Line)
       and then J <= Model.Num_Vars
       and then Model.Is_Integer (J)
       and then Model.Linear.Lower (J) = 0.0
       and then Model.Linear.Upper (J) = 1.0
       and then Model.Linear.Sense = Minimize
       and then Model.Linear.Cost (J) = Cost (Lot, Line)
       --  Each lot goes to one line.
       and then Model.Linear.Row_Min (Lot) = 1.0
       and then Model.Linear.Row_Max (Lot) = 1.0
       and then Model.Linear.A (Lot, J) = 1.0
       --  A line takes what it has room for.
       and then not Has_Lower (Model.Linear.Row_Min (Cost'Last (1) + Line))
       and then
         Model.Linear.Row_Max (Cost'Last (1) + Line) = Capacity (Line)
       and then
         Model.Linear.A (Cost'Last (1) + Line, J) = Load (Lot, Line)
       and then
       (if I not in Lot | Cost'Last (1) + Line
        then Model.Linear.A (I, J) = 0.0);

   --  Any pattern K that was found leaves its last cut, but no piece, beyond
   --  the end of the stock.
   procedure Find_Patterns
     (Stock     : MIP.Length;
      Pieces    : MIP.Length_Vector;
      Kerf      : MIP.Kerf_Width;
      Patterns  : out MIP.Pattern_Table;
      Last      : out Dimension;
      Is_All    : out Boolean;
      Max_Steps : Natural;
      K         : Index)
   with
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Patterns'Last (1) in Index
       and then Patterns'Last (2) = Pieces'Last,
     Post   => Last < Patterns'Last (1)
       and then
       (if K <= Last
        then MIP.Used_Length (Patterns, Pieces, Kerf, K, Pieces'Last)
               <= Spec.Flow.Big (Int64 (Stock) + Int64 (Kerf)));

   --  How many of pieces P there are if X (K) is how often pattern K is used
   function Pieces_Cut
     (Patterns : MIP.Pattern_Table;
      P        : Positive;
      X        : Real_Vector;
      Last     : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Pieces_Cut (Patterns, P, X, Last - 1)
             + Exact (Long_Float (Patterns (Last, P))) * X (Last))
   with
     Global => null,
     Pre    => Patterns'First (1) = 1 and then X'First = 1
       and then P in Patterns'Range (2)
       and then Last <= Patterns'Last (1) and then Last <= X'Last,
     Subprogram_Variant => (Decreases => Last);

   --  Other satisfies the constraints exactly if it gives enough of each
   --  piece and uses no pattern more often than Most_Uses. That is enough for
   --  any Piece that the Pattern has.
   procedure Cut_Stock
     (Patterns       : MIP.Pattern_Table;
      Demand         : MIP.Count_Vector;
      Model          : out Mixed_Problem;
      Other          : Real_Vector;
      Pattern, Piece : Index)
   with
     Global => null,
     Pre    => Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Demand'First = 1
       and then Patterns'Last (1) >= Model.Num_Vars
       and then Patterns'Last (2) = Demand'Last
       and then Model.Num_Rows = Demand'Last
       and then Other'First = 1 and then Other'Last = Model.Num_Vars
       and then Pattern <= Model.Num_Vars and then Piece <= Demand'Last,
     Post   => Model.Linear.Sense = Minimize
       and then Model.Is_Integer (Pattern)
       and then Model.Linear.Cost (Pattern) = 1.0
       and then
       Is_Feasible (Model.Linear, Other, 0.0) =
         ((for all K in 1 .. Model.Num_Vars =>
             Other (K) >= 0.0
             and then Other (K)
               <= Exact (Long_Float (MIP.Most_Uses (Patterns, Demand, K))))
          and then
          (for all P in Demand'Range =>
             Pieces_Cut (Patterns, P, Other, Model.Num_Vars)
               >= Exact (Long_Float (Demand (P)))))
       and then
       (if Patterns (Pattern, Piece) > 0
        then Int64 (MIP.Most_Uses (Patterns, Demand, Pattern))
               * Int64 (Patterns (Pattern, Piece)) >= Int64 (Demand (Piece)));

   --  Any entry K, and any row I and column J
   procedure Unpack
     (S    : Sparse_Matrix;
      A    : out Matrix;
      I, J : Index;
      K    : Entry_Count)
   with
     Global => null,
     Pre    => Is_Well_Formed (S)
       and then A'First (1) = 1 and then A'Last (1) = S.Num_Rows
       and then A'First (2) = 1 and then A'Last (2) = S.Num_Cols
       and then I <= S.Num_Rows and then J <= S.Num_Cols
       and then K <= S.Num_Entries,
     Post   =>
       (if K > 0 and then Sparse.Is_In_Column (S, K, J)
        then A (S.Row (K), J) = S.Value (K))
       and then
       (if not Sparse.Has_Entry (S, I, J) then A (I, J) = 0.0);

end Callers;
