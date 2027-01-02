pragma Ada_2022;
pragma Assertion_Policy (Ghost => Ignore);

with Optimization.Certificates;
with Optimization.Spec.Flow.Lemmas;

package body Callers
  with SPARK_Mode
is
   ---------------------
   -- Linear programs --
   ---------------------

   --  How far along a ray a goal is
   procedure Find_Step
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Goal      : Real;
      Step      : out Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Proves_Unbounded (Model, X, Ray, Tolerance),
     Post   => Is_Reached (Model, X, Ray, Tolerance, Goal, Step);

   procedure Find_Step
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Goal      : Real;
      Step      : out Real)
   is
      Start : constant Real := Value_Of (Model, Exact (X));
      Rate  : constant Real := Descent (Model, Ray);
   begin
      Theorem_Unbounded (Model, X, Ray, Tolerance, 0.0);
      Step := (if Start <= Goal then 0.0 else (Start - Goal) / Rate);
      pragma Assert (if Start > Goal then Step * Rate = Start - Goal);
      Theorem_Unbounded (Model, X, Ray, Tolerance, Step);
   end Find_Step;

   --  What the checks of an answer say
   procedure Compare
     (Model     : Dense_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model, Result) and then Is_Point (Model, Other),
     Post   =>
       (if Certificates.Verify_LP_Optimal (Model, Result, Tolerance)
        then Is_Best (Model, Result, Tolerance, Other))
       and then
       (if Certificates.Verify_Infeasible (Model, Result, Tolerance)
        then Is_Excluded (Model, Result, Tolerance, Other));

   procedure Compare
     (Model     : Dense_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
   begin
      if Certificates.Verify_LP_Optimal (Model, Result, Tolerance)
        and then Is_Feasible (Model, Other, 0.0)
      then
         Theorem_Optimal (Model, Result, Tolerance, Other);
      end if;
      if Certificates.Verify_Infeasible (Model, Result, Tolerance) then
         Theorem_Infeasible (Model, Result.Farkas, Tolerance, Other);
      end if;
   end Compare;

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
   is
   begin
      if Is_Warm then
         LP.Solve_Again (Model, Work, Result, Max_Iterations, Tolerance);
      else
         LP.Solve (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
      for Part in 2 .. Max_Parts loop
         pragma Loop_Invariant (Result.Iterations <= Max_Iterations);
         pragma Loop_Invariant (LP.Is_Proved (Model, Result, Tolerance));
         pragma Loop_Invariant
           (LP.Is_Stopped (Work)
            = (Result.Status in Feasible_Suboptimal | Iteration_Limit));
         exit when not LP.Is_Stopped (Work);
         LP.Continue (Model, Work, Result, Max_Iterations, Tolerance);
      end loop;
      Compare (Model, Result, Tolerance, Other);
      Step := 0.0;
      if Result.Status = Unbounded_Verified then
         Find_Step (Model, Result.X, Result.Ray, Tolerance, Goal, Step);
      end if;
   end Solve_LP;

   procedure Certify_LP
     (Model     : Dense_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
   begin
      Certificates.Certify (Model, Answer, Tolerance);
      Compare (Model, Answer, Tolerance, Other);
   end Certify_LP;

   procedure Bound_LP
     (Model     : Dense_Problem;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean;
      Other     : Real_Vector)
   is
   begin
      Certificates.Get_Dual_Bound (Model, Row_Dual, Tolerance, Bound, Proved);
      if Proved and then Is_Feasible (Model, Other, 0.0) then
         Lemma_Weak_Duality
           (Model, Min_Cost (Model), Sizes (Min_Cost (Model)),
            Oriented (Model.Sense, Row_Dual), Other, 0.0, Exact (Tolerance));
         Lemma_Nothing_Loose
           (Model, Sizes (Min_Cost (Model)),
            Oriented (Model.Sense, Row_Dual), Other);
      end if;
   end Bound_LP;

   procedure Check_LP
     (Model            : Dense_Problem;
      X                : Vector;
      Objective, Bound : Finite_Float;
      Tolerance        : Tolerance_Value;
      Good             : out Boolean)
   is
   begin
      Good := Certificates.Verify_Feasible (Model, X, Tolerance)
        and then Certificates.Verify_Objective (Model, X, Objective, Tolerance)
        and then
          Certificates.Verify_Gap (Model.Sense, Objective, Bound, Tolerance);
   end Check_LP;

   ------------------------
   -- Quadratic programs --
   ------------------------

   procedure Compare
     (Model     : Quadratic_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Model.Linear, Result)
       and then Is_Point (Model.Linear, Other)
       and then Certificates.Verify_QP_Optimal (Model, Result, Tolerance),
     Post   => Is_Best (Model, Result, Tolerance, Other);

   procedure Compare
     (Model     : Quadratic_Problem;
      Result    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
   begin
      if Is_Feasible (Model.Linear, Other, 0.0)
        and then Curvature (Model, Difference (Other, Exact (Result.X))) >= 0.0
      then
         Theorem_QP_Optimal (Model, Result, Tolerance, Other);
      end if;
   end Compare;

   --  Goes from the point of an answer along its ray.
   procedure Follow
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Certificates.Verify_Unbounded (Model, X, Ray, Tolerance)
       and then Step >= 0.0,
     Post   => Is_Better (Model, X, Ray, Tolerance, Step);

   procedure Follow
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real)
   is
   begin
      Theorem_QP_Unbounded (Model, X, Ray, Tolerance, Step);
   end Follow;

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
   is
   begin
      if Is_Warm then
         QP.Solve_Again (Model, Work, Result, Max_Iterations, Tolerance);
      else
         QP.Solve (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
      for Part in 2 .. Max_Parts loop
         pragma Loop_Invariant (Result.Iterations <= Max_Iterations);
         pragma Loop_Invariant (QP.Is_Proved (Model, Result, Tolerance));
         pragma Loop_Invariant
           (QP.Is_Stopped (Work)
            = (Result.Status in Feasible_Suboptimal | Iteration_Limit));
         exit when not QP.Is_Stopped (Work);
         QP.Continue (Model, Work, Result, Max_Iterations, Tolerance);
      end loop;
      case Result.Status is
         when Optimal_Verified    =>
            Compare (Model, Result, Tolerance, Other);
         when Infeasible_Verified =>
            Compare (Model.Linear, Result, Tolerance, Other);
         when Unbounded_Verified  =>
            Follow (Model, Result.X, Result.Ray, Tolerance, Step);
         when others              =>
            null;
      end case;
   end Solve_QP;

   procedure Certify_QP
     (Model     : Quadratic_Problem;
      Answer    : in out Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
   begin
      Certificates.Certify (Model, Answer, Tolerance);
      if Answer.Status = Optimal_Verified then
         Compare (Model, Answer, Tolerance, Other);
      end if;
   end Certify_QP;

   procedure Bound_QP
     (Model     : Quadratic_Problem;
      X         : Vector;
      Row_Dual  : Vector;
      Tolerance : Tolerance_Value;
      Bound     : out Finite_Float;
      Proved    : out Boolean)
   is
   begin
      Certificates.Get_Dual_Bound
        (Model, X, Row_Dual, Tolerance, Bound, Proved);
   end Bound_QP;

   procedure Check_QP
     (Model     : Quadratic_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerance_Value;
      Good      : out Boolean)
   is
   begin
      Good := Certificates.Verify_Objective (Model, X, Objective, Tolerance);
   end Check_QP;

   ----------------------------
   -- Mixed-integer programs --
   ----------------------------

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
   is
   begin
      MIP.Solve (Model, Work, Result, Max_Solves, Max_Iterations, Tolerance);
      for Part in 2 .. Max_Parts loop
         pragma Loop_Invariant
           (Result.Nodes <= Max_Solves
            and then Result.Iterations <= Max_Iterations);
         pragma Loop_Invariant (MIP.Is_Proved (Model, Result, Tolerance));
         pragma Loop_Invariant
           (if Has_All_Bounds (Model.Linear)
            then Mixed.Holds_For_All (Model, Result)
              and then MIP.Is_Search_Of (Model, Work));
         pragma Loop_Invariant
           (if MIP.Is_Stopped (Work)
            then Result.Status in Feasible_Suboptimal | Iteration_Limit);
         exit when not MIP.Is_Stopped (Work);
         MIP.Continue
           (Model, Work, Result, Max_Solves, Max_Iterations, Tolerance);
      end loop;
      --  However many parts it took
      pragma Assert_And_Cut
        (Result.Nodes <= Max_Solves
         and then Result.Iterations <= Max_Iterations
         and then MIP.Is_Proved (Model, Result, Tolerance)
         and then (if MIP.Is_Stopped (Work)
                   then Result.Status in Feasible_Suboptimal
                                       | Iteration_Limit)
         and then (if Has_All_Bounds (Model.Linear)
                   then Mixed.Holds_For_All (Model, Result)));
      pragma Assert
        (if Has_All_Bounds (Model.Linear)
           and then Mixed.Is_Solution (Model, Other)
           and then Result.Status in Optimal_Verified | Feasible_Suboptimal
         then Mixed.Value_Of (Model, Other)
                >= Oriented (Model.Linear.Sense, Result.Dual_Bound));
      Step := 0.0;
      if Result.Status = Unbounded_Verified then
         Find_Step (Model.Linear, Result.X, Result.Ray, Tolerance, Goal, Step);
      end if;
   end Solve_MIP;

   --  What a row may be off is less than one if the part of its size is less
   --  than 0.9, because Primal is at most 0.01.
   procedure Show_Small_Give
     (Bound : Bound_Float; Terms : Real; Tolerance : Tolerances)
   with
     Ghost,
     Global => null,
     Post   =>
       (if Exact (Tolerance.Rounding) * (Terms + abs Exact (Bound)) < 0.9
        then Close_Give (Bound, Terms, Tolerance) < 1.0)
   is
   begin
      pragma Assert (Exact (Tolerance.Primal) <= Exact (1.0E-2));
      pragma Assert (Exact (1.0E-2) < 0.1);
   end Show_Small_Give;

   procedure Keep_Row
     (Model     : Mixed_Problem;
      Work      : in out MIP.Workspace;
      Result    : out Mixed_Solution;
      Tolerance : Tolerances;
      I         : Index)
   is
   begin
      MIP.Solve (Model, Work, Result, Tolerance => Tolerance);
      if Result.Status in Optimal_Verified | Feasible_Suboptimal
        and then Is_Small_Row (Model, Result.X, I, Tolerance)
      then
         Show_Small_Give
           (Model.Linear.Row_Min (I),
            Row_Size (Model.Linear.A, I, Exact (Result.X), Model.Num_Vars),
            Tolerance);
         Show_Small_Give
           (Model.Linear.Row_Max (I),
            Row_Size (Model.Linear.A, I, Exact (Result.X), Model.Num_Vars),
            Tolerance);
         Mixed.Lemmas.Theorem_Whole_Row (Model, Result.X, I, Tolerance);
      end if;
   end Keep_Row;

   -----------------
   -- Assignments --
   -----------------

   procedure Assign
     (Cost   : Cost_Matrix;
      Work   : out Optimization.Flow.Assignment_Workspace;
      Answer : out Assignment;
      Other  : Match_Vector)
   is
   begin
      Optimization.Flow.Solve_Assignment (Cost, Work, Answer);
      Spec.Flow.Lemmas.Theorem_Least_Assignment (Cost, Answer, Other);
   end Assign;

   -------------------
   -- Network flows --
   -------------------

   procedure Send
     (Net               : Network;
      Work              : out Optimization.Flow.Flow_Workspace;
      Answer            : out Flow_Solution;
      Max_Augmentations : Natural;
      Max_Parts         : Positive;
      Other             : Flow_Vector)
   is
   begin
      Optimization.Flow.Solve (Net, Work, Answer, Max_Augmentations);
      for Part in 2 .. Max_Parts loop
         pragma Loop_Invariant (Answer.Iterations <= Max_Augmentations);
         pragma Loop_Invariant (Optimization.Flow.Is_Proved (Net, Answer));
         pragma Loop_Invariant
           (Optimization.Flow.Is_Stopped (Work)
            = (Answer.Status = Iteration_Limit));
         exit when not Optimization.Flow.Is_Stopped (Work);
         Optimization.Flow.Continue (Net, Work, Answer, Max_Augmentations);
      end loop;
      if Answer.Status = Optimal_Verified
        and then Spec.Flow.Is_Flow (Net, Other)
      then
         Spec.Flow.Lemmas.Theorem_Least_Flow (Net, Answer, Other);
      elsif Answer.Status = Infeasible_Verified then
         Spec.Flow.Lemmas.Theorem_No_Flow (Net, Answer.Cut, Other);
      end if;
   end Send;

   procedure Check_Flow
     (Net      : Network;
      Answer   : Flow_Solution;
      Work     : out Optimization.Flow.Flow_Workspace;
      Verified : out Boolean;
      Other    : Flow_Vector)
   is
   begin
      Optimization.Flow.Verify (Net, Answer, Work, Verified);
      if Verified and then Answer.Status = Optimal_Verified
        and then Spec.Flow.Is_Flow (Net, Other)
      then
         Spec.Flow.Lemmas.Theorem_Least_Flow (Net, Answer, Other);
      elsif Verified and then Answer.Status = Infeasible_Verified then
         Spec.Flow.Lemmas.Theorem_No_Flow (Net, Answer.Cut, Other);
      end if;
   end Check_Flow;

   --------------------------------------
   -- Problems that are given in parts --
   --------------------------------------

   procedure Ship
     (Cost           : Cost_Matrix;
      Supply, Demand : Flow_Vector;
      Net            : out Network;
      Good           : out Boolean;
      I, J           : Index;
      Go, Stay       : out Index)
   is
      use Optimization.Flow;
   begin
      Set_Transportation (Cost, Supply, Demand, Net, Good);
      Go := Route (Supply'Last, Demand'Last, I, J);
      Stay := Route (Supply'Last, Demand'Last, I, Demand'Last + 1);
      pragma Assert (Is_Route (Cost, Supply, Demand, Net, I, J, Go));
      pragma Assert
        (Is_Route (Cost, Supply, Demand, Net, I, Demand'Last + 1, Stay));
   end Ship;

   procedure Pack
     (Value, Weight : Coeff_Vector;
      Copies        : Match_Vector;
      Capacity      : Coeff_Float;
      Model         : out Mixed_Problem;
      Other         : Real_Vector)
   is
      W : constant Real_Vector := Oriented (Minimize, Weight);
      V : constant Real_Vector := Oriented (Maximize, Value);
   begin
      MIP.Set_Knapsack (Value, Weight, Copies, Capacity, Model);
      declare
         C : constant Real_Vector := Min_Cost (Model.Linear);
      begin
         for J in 1 .. Model.Num_Vars loop
            pragma Assert (Exact (Model.Linear.A (1, J)) = W (J));
            pragma Assert (C (J) = V (J));
            pragma Loop_Invariant
              (Row_Product (Model.Linear.A, 1, Other, J) = Dot (W, Other, J));
            pragma Loop_Invariant (Dot (C, Other, J) = Dot (V, Other, J));
         end loop;
      end;
   end Pack;

   procedure Assign_Lots
     (Cost, Load : Matrix;
      Capacity   : Coeff_Vector;
      Model      : out Mixed_Problem;
      Lot, Line  : Index;
      I          : Index;
      J          : out Index)
   is
      pragma Unreferenced (I);
   begin
      MIP.Set_Lot_Assignment (Cost, Load, Capacity, Model);
      pragma Assert
        (Model.Linear.Row_Max (Cost'Last (1) + Line) = Capacity (Line));
      pragma Assert
        (not Has_Lower (Model.Linear.Row_Min (Cost'Last (1) + Line)));
      J := MIP.Choice (Cost'Last (2), Lot, Line);
      pragma Assert
        (MIP.Is_Choice
           (Cost, Load, Model.Linear.Cost, Model.Linear.A, Lot, Line, J));
      pragma Assert
        (for all Row in 1 .. Model.Num_Rows =>
           Model.Linear.A (Row, J) =
             (if Row = Lot then 1.0
              elsif Row = Cost'Last (1) + Line then Load (Lot, Line)
              else 0.0));
   end Assign_Lots;

   procedure Find_Patterns
     (Stock     : MIP.Length;
      Pieces    : MIP.Length_Vector;
      Kerf      : MIP.Kerf_Width;
      Patterns  : out MIP.Pattern_Table;
      Last      : out Dimension;
      Is_All    : out Boolean;
      Max_Steps : Natural;
      K         : Index)
   is
      pragma Unreferenced (K);
   begin
      MIP.Make_Patterns
        (Stock, Pieces, Kerf, Patterns, Last, Is_All, Max_Steps);
   end Find_Patterns;

   --  Row P of the model counts pieces P.
   procedure Count_Pieces
     (Patterns : MIP.Pattern_Table;
      P        : Index;
      Model    : Dense_Problem;
      X        : Real_Vector)
   with
     Global => null,
     Pre    => Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Patterns'Last (1) >= Model.Num_Vars
       and then P <= Patterns'Last (2) and then P <= Model.Num_Rows
       and then Is_Point (Model, X)
       and then
       (for all K in 1 .. Model.Num_Vars =>
          Model.A (P, K) = Long_Float (Patterns (K, P))),
     Post   => Row_Product (Model.A, P, X, Model.Num_Vars)
       = Pieces_Cut (Patterns, P, X, Model.Num_Vars);

   procedure Count_Pieces
     (Patterns : MIP.Pattern_Table;
      P        : Index;
      Model    : Dense_Problem;
      X        : Real_Vector)
   is
   begin
      for K in 1 .. Model.Num_Vars loop
         pragma Assert (Model.A (P, K) = Long_Float (Patterns (K, P)));
         pragma Loop_Invariant
           (Row_Product (Model.A, P, X, K) = Pieces_Cut (Patterns, P, X, K));
      end loop;
   end Count_Pieces;

   procedure Cut_Stock
     (Patterns       : MIP.Pattern_Table;
      Demand         : MIP.Count_Vector;
      Model          : out Mixed_Problem;
      Other          : Real_Vector;
      Pattern, Piece : Index)
   is
      pragma Unreferenced (Pattern, Piece);
   begin
      MIP.Set_Cutting_Stock (Patterns, Demand, Model);
      for P in Demand'Range loop
         Count_Pieces (Patterns, P, Model.Linear, Other);
         pragma Loop_Invariant
           (for all Q in 1 .. P =>
              Row_Product (Model.Linear.A, Q, Other, Model.Num_Vars)
                = Pieces_Cut (Patterns, Q, Other, Model.Num_Vars));
      end loop;
   end Cut_Stock;

   procedure Unpack
     (S    : Sparse_Matrix;
      A    : out Matrix;
      I, J : Index;
      K    : Entry_Count)
   is
      pragma Unreferenced (I, K);
   begin
      Sparse.Unpack (S, A);
      pragma Assert (Sparse.Is_Same_Column (S, A, J));
   end Unpack;

end Callers;
