pragma Ada_2022;

with Optimization.Linalg;
with Optimization.Spec.Mixed.Lemmas;

package body Optimization.MIP
  with SPARK_Mode
is
   pragma Assertion_Policy (Contract_Cases => Ignore);  --  in every build

   use Optimization.Linalg;
   use Optimization.Spec.Mixed;
   use Optimization.Spec.Mixed.Lemmas;
   use type Spec.Real;

   function Same_Size
     (Model : Mixed_Problem; Node : Dense_Problem) return Boolean
   is
     (Node.Num_Vars = Model.Num_Vars and then Node.Num_Rows = Model.Num_Rows)
   with Global => null;

   --  What Result holds of the search is right.
   function Is_Kept
     (Model     : Mixed_Problem;
      Result    : Mixed_Solution;
      State     : Search;
      Tolerance : Tolerances) return Boolean
   is
     ((if State.Has_Point
       then Is_Feasible_Point (Model, Result.X, Result.Objective, Tolerance))
      and then
      (if State.Is_Unbounded
       then State.Has_Point
         and then
           Certificates.Verify_Unbounded
             (Model.Linear, Result.X, Result.Ray, Tolerance)))
   with
     Ghost,
     Global => null,
     Pre    => Result.Num_Vars = Model.Num_Vars;

   procedure Clear (Result : out Mixed_Solution)
   with
     Global => null,
     Post   => Result.Status = Invalid_Model
       and then Result.Nodes = 0 and then Result.Iterations = 0
   is
   begin
      Result.Status := Invalid_Model;
      Result.Nodes := 0;
      Result.Iterations := 0;
      Result.Objective := 0.0;
      Result.Dual_Bound := 0.0;
      Result.X := [others => 0.0];
      Result.Ray := [others => 0.0];
   end Clear;

   --  Every point has a whole number as its objective value, and the proofs
   --  of the bounds use no tolerance, since no variable lacks a bound.
   function Has_Whole_Cost (Model : Mixed_Problem) return Boolean is
     (for all J in 1 .. Model.Num_Vars =>
        Has_Lower (Model.Linear.Lower (J))
        and then Has_Upper (Model.Linear.Upper (J))
        and then
          (if Model.Is_Integer (J) then Is_Whole (Model.Linear.Cost (J))
           else Model.Linear.Cost (J) = 0.0))
   with Global => null;

   ---------------------
   -- Nothing is lost --
   ---------------------

   --  The next functions say why the end of the search is an answer for all
   --  points: each solution is in an open node, or it was in a closed one,
   --  and then State knows a bound for it. They are about programs whose
   --  variables all have two bounds, and only the proof uses them.

   --  P is in node K, and the floor of that node holds for it.
   function Is_In_Node
     (Model : Mixed_Problem; Pool : Node_Pool; K : Index; P : Point)
      return Boolean
   is
     ((for all J in 1 .. Model.Num_Vars =>
         Spec.Exact (Pool.Low (K, J)) <= P.X (J)
         and then P.X (J) <= Spec.Exact (Pool.High (K, J)))
      and then Value_Of (Model, P) >= Spec.Exact (Pool.Floor (K)))
   with
     Ghost,
     Global => null,
     Pre    => Pool.Num_Vars = Model.Num_Vars and then K <= Pool.Max_Nodes
       and then P.Num_Vars = Model.Num_Vars;

   --  If the search ended now, its answer would hold for P.
   function Is_Closed
     (Model : Mixed_Problem; State : Search; P : Point) return Boolean
   is
     ((State.Has_Point or else State.Was_Full or else State.Is_Undecided)
      and then Value_Of (Model, P) >= Spec.Exact (State.Least))
   with
     Ghost,
     Global => null,
     Pre    => P.Num_Vars = Model.Num_Vars;

   function Is_Known
     (Model : Mixed_Problem; Pool : Node_Pool; State : Search; P : Point)
      return Boolean
   is
     (Is_Closed (Model, State, P)
      or else
      (for some K in 1 .. State.Open => Is_In_Node (Model, Pool, K, P)))
   with
     Ghost,
     Global => null,
     Pre    => Pool.Num_Vars = Model.Num_Vars
       and then State.Open <= Pool.Max_Nodes
       and then P.Num_Vars = Model.Num_Vars;

   --  Every open node has two bounds for each variable.
   function Is_Regular
     (Model : Mixed_Problem; Pool : Node_Pool; State : Search) return Boolean
   is
     (not State.Has_Ray
      and then (if State.Is_Whole then Has_Whole_Cost (Model))
      and then Pool.Num_Vars = Model.Num_Vars
      and then State.Open <= Pool.Max_Nodes
      and then
      (for all K in 1 .. State.Open =>
         (for all J in 1 .. Model.Num_Vars =>
            Has_Lower (Pool.Low (K, J))
            and then Has_Upper (Pool.High (K, J)))))
   with
     Ghost,
     Global => null;

   function Is_Complete
     (Model : Mixed_Problem; Pool : Node_Pool; State : Search) return Boolean
   is
     (Is_Regular (Model, Pool, State)
      and then
      (for all P in Every_Point =>
         (if Is_Solution (Model, P)
          then Is_Known (Model, Pool, State, P))))
   with
     Ghost,
     Global => null;

   --  The same together with the node at hand, for which Floor is a bound
   function Is_Complete_With
     (Model : Mixed_Problem;
      Node  : Dense_Problem;
      Pool  : Node_Pool;
      State : Search;
      Floor : Finite_Float) return Boolean
   is
     (Is_Regular (Model, Pool, State)
      and then Is_Node_Of (Model.Linear, Node)
      and then Spec.Has_All_Bounds (Node)
      and then
      (for all P in Every_Point =>
         (if Is_Solution (Model, P)
          then Is_Known (Model, Pool, State, P)
            or else
            (Is_In_Box (Node.Lower, Node.Upper, P.X)
             and then Value_Of (Model, P) >= Spec.Exact (Floor)))))
   with
     Ghost,
     Global => null;

   --  The same for what the search keeps in its workspace
   function Is_On_Course
     (Model : Mixed_Problem; Work : Workspace; State : Search) return Boolean
   is
     (Is_Node_Of (Model.Linear, Work.Node)
      and then Is_Complete (Model, Work.Pool, State))
   with
     Ghost,
     Global => null;

   function Is_Search_Of
     (Model : Mixed_Problem; Work : Workspace) return Boolean
   is
     (if Work.Is_Stopped then Is_On_Course (Model, Work, Work.State));

   --  The first Count nodes are the same in both.
   function Is_Same_Pool
     (Before, After : Node_Pool; Count : Dimension) return Boolean
   is
     (for all K in 1 .. Count =>
        (for all V in 1 .. Before.Num_Vars =>
           After.Low (K, V) = Before.Low (K, V)
           and then After.High (K, V) = Before.High (K, V))
        and then After.Floor (K) = Before.Floor (K))
   with
     Ghost,
     Global => null,
     Pre    => After.Num_Vars = Before.Num_Vars
       and then Count <= Before.Max_Nodes and then Count <= After.Max_Nodes;

   --  After is Before, but perhaps with a better point.
   function Is_Same_Search (Before, After : Search) return Boolean is
     (After.Open = Before.Open
      and then After.Least = Before.Least
      and then After.Was_Full = Before.Was_Full
      and then After.Is_Undecided = Before.Is_Undecided
      and then After.Is_Whole = Before.Is_Whole
      and then After.Has_Ray = Before.Has_Ray
      and then (if Before.Has_Point then After.Has_Point))
   with
     Ghost,
     Global => null;

   --  The steps of the proof that nothing is lost. No build has code for them.
   package Steps is
      pragma Assertion_Policy (Ghost => Ignore);

      procedure Lemma_New_Point
        (Model         : Mixed_Problem;
         Node          : Dense_Problem;
         Pool          : Node_Pool;
         Before, After : Search;
         Floor         : Finite_Float)
      with
        Ghost,
        Global => null,
        Pre    => Is_Same_Search (Before, After),
        Post   =>
          (if Is_Complete_With (Model, Node, Pool, Before, Floor)
           then Is_Complete_With (Model, Node, Pool, After, Floor));

      --  Other bounds of the variables make another node of the problem.
      procedure Lemma_Other_Bounds (Linear, Before, After : Dense_Problem)
      with
        Ghost,
        Global => null,
        Pre    => After.Num_Vars = Before.Num_Vars
          and then After.Num_Rows = Before.Num_Rows
          and then After.Sense = Before.Sense
          and then
          (for all J in 1 .. Before.Num_Vars =>
             After.Cost (J) = Before.Cost (J))
          and then
          (for all I in 1 .. Before.Num_Rows =>
             After.Row_Min (I) = Before.Row_Min (I)
             and then After.Row_Max (I) = Before.Row_Max (I)
             and then
             (for all J in 1 .. Before.Num_Vars =>
                After.A (I, J) = Before.A (I, J))),
        Post   =>
          (if Is_Node_Of (Linear, Before) then Is_Node_Of (Linear, After));

      --  The last of the open nodes becomes the node at hand.
      procedure Lemma_Taken
        (Model  : Mixed_Problem;
         Node   : Dense_Problem;
         Pool   : Node_Pool;
         Before : Search)
      with
        Ghost,
        Global => null,
        Pre    => Before.Open in 1 .. Pool.Max_Nodes
          and then Pool.Num_Vars = Model.Num_Vars
          and then Same_Size (Model, Node)
          and then
          (for all V in 1 .. Model.Num_Vars =>
             Node.Lower (V) = Pool.Low (Before.Open, V)
             and then Node.Upper (V) = Pool.High (Before.Open, V)),
        Post   =>
          (if Is_Complete (Model, Pool, Before)
             and then Is_Node_Of (Model.Linear, Node)
           then Is_Complete_With
                  (Model, Node, Pool,
                   (Before with delta Open => Before.Open - 1),
                   Pool.Floor (Before.Open)));

      --  The node at hand is closed: its floor bounds After.Least.
      procedure Lemma_Closed
        (Model         : Mixed_Problem;
         Node          : Dense_Problem;
         Pool          : Node_Pool;
         Before, After : Search;
         Floor         : Finite_Float)
      with
        Ghost,
        Global => null,
        Pre    => After.Open = Before.Open
          and then After.Is_Whole = Before.Is_Whole
          and then After.Has_Ray = Before.Has_Ray
          and then (After.Has_Point or else After.Was_Full
                    or else After.Is_Undecided)
          and then After.Least <= Before.Least
          and then After.Least <= Floor,
        Post   =>
          (if Is_Complete_With (Model, Node, Pool, Before, Floor)
           then Is_Complete (Model, Pool, After));

      --  Two new nodes, for J up to Split and from Split + 1, replace the node
      --  at hand.
      procedure Lemma_Branched
        (Model         : Mixed_Problem;
         Node          : Dense_Problem;
         Before, After : Node_Pool;
         State         : Search;
         J             : Index;
         Split, Bound  : Finite_Float)
      with
        Ghost,
        Global => null,
        Pre    => Before.Num_Vars = Model.Num_Vars
          and then After.Num_Vars = Model.Num_Vars
          and then After.Max_Nodes = Before.Max_Nodes
          and then State.Open <= Before.Max_Nodes - 2
          and then Same_Size (Model, Node)
          and then J <= Model.Num_Vars and then abs Split <= Max_Integer
          and then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P)
              then P.X (J) <= Spec.Exact (Split)
                or else P.X (J) >= Spec.Exact (Split + 1.0)))
          and then Is_Same_Pool (Before, After, State.Open)
          and then
          (for all V in 1 .. Model.Num_Vars =>
             After.Low (State.Open + 1, V)
               = (if V = J then Split + 1.0 else Node.Lower (V))
             and then After.High (State.Open + 1, V) = Node.Upper (V)
             and then After.Low (State.Open + 2, V) = Node.Lower (V)
             and then After.High (State.Open + 2, V)
               = (if V = J then Split else Node.Upper (V)))
          and then After.Floor (State.Open + 1) = Bound
          and then After.Floor (State.Open + 2) = Bound,
        Post   =>
          (if Is_Complete_With (Model, Node, Before, State, Bound)
           then Is_Complete
                  (Model, After, (State with delta Open => State.Open + 2)));

      --  What is below State.Least and every floor is a bound.
      procedure Lemma_Bound
        (Model        : Mixed_Problem;
         Pool         : Node_Pool;
         State        : Search;
         Least, Bound : Finite_Float)
      with
        Ghost,
        Global => null,
        Pre    => Pool.Num_Vars = Model.Num_Vars
          and then State.Open <= Pool.Max_Nodes
          and then Least <= State.Least
          and then (for all K in 1 .. State.Open => Least <= Pool.Floor (K))
          and then Spec.Oriented (Model.Linear.Sense, Bound)
                     <= Spec.Exact (Least),
        Post   =>
          (if Is_Complete (Model, Pool, State) then Is_Bound (Model, Bound));

      --  The first node, which holds every solution
      procedure Lemma_First_Node
        (Model : Mixed_Problem;
         Node  : Dense_Problem;
         Pool  : Node_Pool;
         State : Search)
      with
        Ghost,
        Global => null,
        Pre    => Pool.Num_Vars = Model.Num_Vars
          and then Same_Size (Model, Node)
          and then State.Open = 1
          and then
          (for all V in 1 .. Model.Num_Vars =>
             Pool.Low (1, V) = Node.Lower (V)
             and then Pool.High (1, V) = Node.Upper (V)),
        Post   =>
          (if not State.Has_Ray
             and then (if State.Is_Whole then Has_Whole_Cost (Model))
             and then Spec.Has_All_Bounds (Node)
             and then
             (for all P in Every_Point =>
                (if Is_Solution (Model, P)
                 then Is_In_Box (Node.Lower, Node.Upper, P.X)
                   and then
                   Value_Of (Model, P) >= Spec.Exact (Pool.Floor (1))))
           then Is_Complete (Model, Pool, State));

      --  The same if a variable has no value in it
      procedure Lemma_No_Node (Model : Mixed_Problem; Node : Dense_Problem)
      with
        Ghost,
        Global => null,
        Pre    => Same_Size (Model, Node)
          and then
          (for some J in 1 .. Model.Num_Vars =>
             Node.Lower (J) > Node.Upper (J)),
        Post   =>
          (if (for all P in Every_Point =>
                 (if Is_Solution (Model, P)
                  then Is_In_Box (Node.Lower, Node.Upper, P.X)))
           then Has_No_Solution (Model));
   end Steps;

   package body Steps is
      pragma Assertion_Policy (Ghost => Ignore);

      procedure Lemma_New_Point
        (Model         : Mixed_Problem;
         Node          : Dense_Problem;
         Pool          : Node_Pool;
         Before, After : Search;
         Floor         : Finite_Float)
      is null;

      procedure Lemma_Other_Bounds (Linear, Before, After : Dense_Problem) is
      null;

      procedure Lemma_Taken
        (Model  : Mixed_Problem;
         Node   : Dense_Problem;
         Pool   : Node_Pool;
         Before : Search)
      is null;

      procedure Lemma_Closed
        (Model         : Mixed_Problem;
         Node          : Dense_Problem;
         Pool          : Node_Pool;
         Before, After : Search;
         Floor         : Finite_Float)
      is null;

      procedure Lemma_Still_Regular
        (Model : Mixed_Problem; Before, After : Node_Pool; State : Search)
      with
        Ghost,
        Global => null,
        Pre    => Is_Regular (Model, Before, State)
          and then After.Num_Vars = Model.Num_Vars
          and then State.Open <= After.Max_Nodes
          and then Is_Same_Pool (Before, After, State.Open),
        Post   => Is_Regular (Model, After, State)
      is
      begin
         null;
      end Lemma_Still_Regular;

      procedure Lemma_Branched
        (Model         : Mixed_Problem;
         Node          : Dense_Problem;
         Before, After : Node_Pool;
         State         : Search;
         J             : Index;
         Split, Bound  : Finite_Float)
      is
      begin
         if Is_Complete_With (Model, Node, Before, State, Bound) then
            Lemma_Still_Regular (Model, Before, After, State);
            pragma Assert
              (for all P in Every_Point =>
                 (for all K in 1 .. State.Open =>
                    (if P.Num_Vars = Model.Num_Vars
                       and then Is_In_Node (Model, Before, K, P)
                     then Is_In_Node (Model, After, K, P))));
            pragma Assert
              (for all P in Every_Point =>
                 (if P.Num_Vars = Model.Num_Vars
                    and then Is_In_Box (Node.Lower, Node.Upper, P.X)
                    and then Value_Of (Model, P) >= Spec.Exact (Bound)
                  then
                    (if P.X (J) <= Spec.Exact (Split)
                     then Is_In_Node (Model, After, State.Open + 2, P))
                    and then
                    (if P.X (J) >= Spec.Exact (Split + 1.0)
                     then Is_In_Node (Model, After, State.Open + 1, P))));
         end if;
      end Lemma_Branched;

      procedure Lemma_Bound
        (Model        : Mixed_Problem;
         Pool         : Node_Pool;
         State        : Search;
         Least, Bound : Finite_Float)
      is
      begin
         pragma Assert
           (for all P in Every_Point =>
              (if P.Num_Vars = Model.Num_Vars
                 and then Is_Closed (Model, State, P)
               then Value_Of (Model, P) >= Spec.Exact (Least)));
         pragma Assert
           (for all P in Every_Point =>
              (for all K in 1 .. State.Open =>
                 (if P.Num_Vars = Model.Num_Vars
                    and then Is_In_Node (Model, Pool, K, P)
                  then Value_Of (Model, P) >= Spec.Exact (Least))));
         pragma Assert
           (for all P in Every_Point =>
              (if P.Num_Vars = Model.Num_Vars
                 and then Is_Known (Model, Pool, State, P)
               then Value_Of (Model, P)
                      >= Spec.Oriented (Model.Linear.Sense, Bound)));
      end Lemma_Bound;

      procedure Lemma_First_Node
        (Model : Mixed_Problem;
         Node  : Dense_Problem;
         Pool  : Node_Pool;
         State : Search)
      is
      begin
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
                 and then Is_In_Box (Node.Lower, Node.Upper, P.X)
                 and then Value_Of (Model, P) >= Spec.Exact (Pool.Floor (1))
               then Is_In_Node (Model, Pool, State.Open, P)));
      end Lemma_First_Node;

      procedure Lemma_No_Node (Model : Mixed_Problem; Node : Dense_Problem) is
      begin
         pragma Assert
           (for all J in 1 .. Model.Num_Vars =>
              (if Node.Lower (J) > Node.Upper (J)
               then Spec.Exact (Node.Lower (J))
                      > Spec.Exact (Node.Upper (J))));
         pragma Assert
           (for all P in Every_Point =>
              (if P.Num_Vars = Model.Num_Vars
               then not Is_In_Box (Node.Lower, Node.Upper, P.X)));
      end Lemma_No_Node;
   end Steps;

   -----------------------
   -- The pool of nodes --
   -----------------------

   --  Node K is the box Lower .. Upper, but with Low .. High for variable J.
   --  No node is empty.
   procedure Put_Node
     (Pool         : in out Node_Pool;
      K, J         : Index;
      Lower, Upper : Bound_Vector;
      Low, High    : Bound_Float;
      Floor        : Finite_Float)
   with
     Global => null,
     Pre    => K <= Pool.Max_Nodes and then J <= Pool.Num_Vars
       and then Lower'First = 1 and then Lower'Last = Pool.Num_Vars
       and then Upper'First = 1 and then Upper'Last = Pool.Num_Vars
       and then Low <= High,
     Post   =>
       (for all V in 1 .. Pool.Num_Vars =>
          Pool.Low (K, V) = (if V = J then Low else Lower (V))
          and then Pool.High (K, V) = (if V = J then High else Upper (V)))
       and then Pool.Floor (K) = Floor,
     Contract_Cases =>
       (True =>
          (for all L in 1 .. Pool.Max_Nodes =>
             (if L /= K
              then
                (for all V in 1 .. Pool.Num_Vars =>
                   Pool.Low (L, V) = Pool.Low'Old (L, V)
                   and then Pool.High (L, V) = Pool.High'Old (L, V))
                and then Pool.Floor (L) = Pool.Floor'Old (L))))
   is
      pragma Assertion_Policy (Loop_Invariant => Ignore);
   begin
      for V in 1 .. Pool.Num_Vars loop
         Pool.Low (K, V) := (if V = J then Low else Lower (V));
         Pool.High (K, V) := (if V = J then High else Upper (V));
         pragma Loop_Invariant
           (for all W in 1 .. V =>
              Pool.Low (K, W) = (if W = J then Low else Lower (W))
              and then Pool.High (K, W) = (if W = J then High else Upper (W)));
         pragma Loop_Invariant
           (for all L in 1 .. Pool.Max_Nodes =>
              (if L /= K
               then
                 (for all W in 1 .. Pool.Num_Vars =>
                    Pool.Low (L, W) = Pool.Low'Loop_Entry (L, W)
                    and then Pool.High (L, W) = Pool.High'Loop_Entry (L, W))));
      end loop;
      Pool.Floor (K) := Floor;
   end Put_Node;

   procedure Take_Node
     (Pool : Node_Pool; K : Index; Lower, Upper : in out Bound_Vector)
   with
     Global => null,
     Pre    => K <= Pool.Max_Nodes
       and then Lower'First = 1 and then Lower'Last = Pool.Num_Vars
       and then Upper'First = 1 and then Upper'Last = Pool.Num_Vars,
     Post   =>
       (for all V in 1 .. Pool.Num_Vars =>
          Lower (V) = Pool.Low (K, V) and then Upper (V) = Pool.High (K, V))
   is
   begin
      for V in Lower'Range loop
         Lower (V) := Pool.Low (K, V);
         Upper (V) := Pool.High (K, V);
         pragma Loop_Invariant
           (for all W in 1 .. V =>
              Lower (W) = Pool.Low (K, W)
              and then Upper (W) = Pool.High (K, W));
      end loop;
   end Take_Node;

   --  The box of all points, with whole numbers as the bounds of variables
   --  that must be one
   procedure Load
     (Model    : Mixed_Problem;
      Node     : out Dense_Problem;
      Can_Rise : out Flag_Vector;
      Is_Empty : out Boolean)
   with
     Global => null,
     Pre    => Node.Num_Vars = Model.Num_Vars
       and then Node.Num_Rows = Model.Num_Rows
       and then Is_Valid (Model)
       and then Can_Rise'First = 1 and then Can_Rise'Last = Model.Num_Vars,
     Post   => Is_Empty
       = (for some J in 1 .. Model.Num_Vars =>
            Node.Lower (J) > Node.Upper (J)),
     Contract_Cases =>
       (Spec.Has_All_Bounds (Model.Linear) =>
          Is_Node_Of (Model.Linear, Node)
          and then Spec.Has_All_Bounds (Node)
          and then
          (for all P in Every_Point =>
             (if Is_Solution (Model, P)
              then Is_In_Box (Node.Lower, Node.Upper, P.X)
                and then
                Value_Of (Model, P) >= Spec.Exact (Finite_Float'First))),
        others => True)
   is
      pragma Assertion_Policy (Ghost => Ignore, Loop_Invariant => Ignore);
      Low, High : Bound_Float;
   begin
      Is_Empty := False;
      Node := Model.Linear;
      for J in Can_Rise'Range loop
         if Model.Is_Integer (J) then
            Low := Long_Float'Ceiling (Model.Linear.Lower (J));
            High := Long_Float'Floor (Model.Linear.Upper (J));
            Is_Empty := Is_Empty or else Low > High;
            Node.Lower (J) := Low;
            Node.Upper (J) := High;
         end if;
         Can_Rise (J) :=
           (for all I in 1 .. Model.Num_Rows =>
              (if Model.Linear.A (I, J) > 0.0
               then not Has_Upper (Model.Linear.Row_Max (I))
               elsif Model.Linear.A (I, J) < 0.0
               then not Has_Lower (Model.Linear.Row_Min (I))));
         pragma Loop_Invariant
           (Is_Empty
              = (for some K in 1 .. J => Node.Lower (K) > Node.Upper (K)));
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              (if Model.Is_Integer (K)
               then Node.Lower (K)
                      = Long_Float'Ceiling (Model.Linear.Lower (K))
                 and then Node.Upper (K)
                            = Long_Float'Floor (Model.Linear.Upper (K))
               else Node.Lower (K) = Model.Linear.Lower (K)
                 and then Node.Upper (K) = Model.Linear.Upper (K)));
         pragma Loop_Invariant
           (for all K in J + 1 .. Model.Num_Vars =>
              Node.Lower (K) = Model.Linear.Lower (K)
              and then Node.Upper (K) = Model.Linear.Upper (K));
      end loop;
      Theorem_Rounded_Box (Model, Node.Lower, Node.Upper);
   end Load;

   -----------------------
   -- Points and bounds --
   -----------------------

   --  A point no better than Bound does not improve on Best by more than half
   --  of what Verify_Gap accepts. So the gap at the end, where Best may be
   --  smaller, is small enough as well.
   function Is_Near
     (Best, Bound : Finite_Float; Tolerance : Tolerance_Value) return Boolean
   is
     (Best - Bound <= 0.5 * Tolerance * Long_Float'Max (1.0, abs Bound))
   with Global => null;

   function Within_Node
     (Node : Dense_Problem; J : Index; X : Finite_Float) return Finite_Float
   is
     (Long_Float'Max (Node.Lower (J), Long_Float'Min (Node.Upper (J), X)))
   with
     Global => null,
     Pre    => J <= Node.Num_Vars;

   --  The numbers of the linear program that must be whole differ from whole
   --  ones by up to this if only rounding errors are to blame.
   Noise : constant := 1.0E-6;

   --  The point of the linear program, with whole numbers where they must be:
   --  the nearest ones or, for Safely, larger ones where no row minds and
   --  smaller ones elsewhere
   procedure Round_Point
     (Model    : Mixed_Problem;
      Node     : Dense_Problem;
      Answer   : Solution;
      Can_Rise : Flag_Vector;
      Safely   : Boolean;
      Point    : out Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, Node) and then Same_Shape (Node, Answer)
       and then Can_Rise'First = 1 and then Can_Rise'Last = Model.Num_Vars
       and then Point'First = 1 and then Point'Last = Model.Num_Vars
   is
      X, Nearest : Long_Float;
   begin
      for J in Point'Range loop
         X := Answer.X (J);
         if Model.Is_Integer (J) then
            Nearest := Long_Float'Rounding (X);
            X := Within_Node
              (Node, J,
               (if not Safely or else abs (X - Nearest) <= Noise then Nearest
                elsif Can_Rise (J) then Long_Float'Ceiling (X)
                else Long_Float'Floor (X)));
         end if;
         Point (J) := X;
      end loop;
   end Round_Point;

   --  Keeps Point if it is feasible and better than the best so far.
   procedure Offer_Point
     (Model     : Mixed_Problem;
      Point     : Vector;
      Result    : in out Mixed_Solution;
      State     : in out Search;
      Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Point'First = 1 and then Point'Last = Model.Num_Vars
       and then Result.Num_Vars = Model.Num_Vars
       and then not State.Is_Unbounded
       and then Is_Kept (Model, Result, State, Tolerance),
     Post   => Is_Kept (Model, Result, State, Tolerance)
       and then Is_Same_Search (State'Old, State)
       and then (if State.Is_Unbounded then State.Has_Ray)
       and then Result.Nodes = Result.Nodes'Old
       and then Result.Iterations = Result.Iterations'Old
   is
      Value : constant Finite_Float :=
        Certificates.Objective_Of (Model.Linear, Point);
   begin
      if (State.Has_Point
          and then Signed (Model.Linear.Sense, Value) >= State.Best)
        or else not Is_Feasible_Point (Model, Point, Value, Tolerance)
      then
         return;
      end if;
      Result.X := Point;
      Result.Objective := Value;
      State.Has_Point := True;
      State.Best := Signed (Model.Linear.Sense, Value);
      State.Is_Unbounded := State.Has_Ray
        and then Certificates.Verify_Unbounded
                   (Model.Linear, Result.X, Result.Ray, Tolerance);
   end Offer_Point;

   --  Tries the point of the linear program, rounded in both ways.
   procedure Try_Points
     (Model     : Mixed_Problem;
      Node      : Dense_Problem;
      Answer    : Solution;
      Can_Rise  : Flag_Vector;
      Point     : out Vector;
      Result    : in out Mixed_Solution;
      State     : in out Search;
      Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Node) and then Same_Shape (Node, Answer)
       and then Can_Rise'First = 1 and then Can_Rise'Last = Model.Num_Vars
       and then Point'First = 1 and then Point'Last = Model.Num_Vars
       and then Result.Num_Vars = Model.Num_Vars
       and then not State.Is_Unbounded
       and then Is_Kept (Model, Result, State, Tolerance),
     Post   => Is_Kept (Model, Result, State, Tolerance)
       and then Is_Same_Search (State'Old, State)
       and then (if State.Is_Unbounded then State.Has_Ray)
       and then Result.Nodes = Result.Nodes'Old
       and then Result.Iterations = Result.Iterations'Old
   is
   begin
      for Safely in Boolean loop
         Round_Point (Model, Node, Answer, Can_Rise, Safely, Point);
         Offer_Point (Model, Point, Result, State, Tolerance);
         exit when State.Is_Unbounded;
         pragma Loop_Invariant (not State.Is_Unbounded);
         pragma Loop_Invariant (Is_Same_Search (State'Loop_Entry, State));
         pragma Loop_Invariant
           (Result.Nodes = Result.Nodes'Loop_Entry
            and then Result.Iterations = Result.Iterations'Loop_Entry);
         pragma Loop_Invariant (Is_Kept (Model, Result, State, Tolerance));
      end loop;
   end Try_Points;

   ---------------
   -- Branching --
   ---------------

   --  The variable that is furthest from a whole number, or 0 if there is
   --  only one value left for each. The node becomes two, with the values up
   --  to Split and from Split + 1.
   procedure Choose_Branch
     (Model  : Mixed_Problem;
      Node   : Dense_Problem;
      Answer : Solution;
      J      : out Dimension;
      Split  : out Finite_Float)
   with
     Global => null,
     Pre    => Same_Size (Model, Node) and then Same_Shape (Node, Answer),
     Post   => J <= Model.Num_Vars
       and then
       (if J > 0
        then Model.Is_Integer (J)
          and then abs Split <= Max_Integer and then Is_Whole (Split)
          and then Split >= Node.Lower (J)
          and then Split + 1.0 <= Node.Upper (J))
   is
      Is_Solved : constant Boolean := Answer.Status = Optimal_Verified;
      Low, High : Bound_Float;
      X, Cut    : Finite_Float;
      Distance  : Long_Float;
      Furthest  : Long_Float := -1.0;
   begin
      J := 0;
      Split := 0.0;
      for K in 1 .. Model.Num_Vars loop
         Low := Node.Lower (K);
         High := Node.Upper (K);
         if Model.Is_Integer (K)
           and then Low >= -Max_Integer and then High <= Max_Integer
         then
            X := (if Is_Solved then Within_Node (Node, K, Answer.X (K))
                  else 0.5 * (Low + High));
            Cut := Long_Float'Floor
              (Long_Float'Max (Low, Long_Float'Min (High - 1.0, X)));
            Distance := abs (X - Long_Float'Rounding (X));
            if Distance > Furthest
              and then Cut >= Low and then Cut + 1.0 <= High
            then
               J := K;
               Furthest := Distance;
               Split := Cut;
            end if;
         end if;
         pragma Loop_Invariant (J <= K);
         pragma Loop_Invariant
           (if J > 0
            then Model.Is_Integer (J)
              and then abs Split <= Max_Integer and then Is_Whole (Split)
              and then Split >= Node.Lower (J)
              and then Split + 1.0 <= Node.Upper (J));
      end loop;
   end Choose_Branch;

   --  One of the rows that allow no more than rounding errors is out of its
   --  bounds for every point of the node. The certificates of the linear
   --  programs cannot see that if it is by less than Tolerance.Primal for the
   --  size of the bound.
   procedure Find_Broken_Row
     (Model     : Mixed_Problem;
      Node      : Dense_Problem;
      Tolerance : Tolerances;
      I         : out Dimension)
   with
     Global => null,
     Pre    => Same_Size (Model, Node),
     Post   => I <= Node.Num_Rows
       and then (if I > 0 then Spec.Is_Out_Of_Reach (Node, I))
   is
   begin
      I := 0;
      for K in 1 .. Node.Num_Rows loop
         if Is_Whole_Row (Model, K)
           and then Certificates.Verify_Out_Of_Reach (Node, K, Tolerance)
         then
            I := K;
            return;
         end if;
         pragma Loop_Invariant (I = 0);
      end loop;
   end Find_Broken_Row;

   --  Replaces the node at hand by two smaller ones, if there is a variable
   --  to split it by and room for them. The one with the smaller values comes
   --  next.
   procedure Branch
     (Model  : Mixed_Problem;
      Node   : Dense_Problem;
      Answer : Solution;
      Pool   : in out Node_Pool;
      State  : in out Search;
      Bound  : Finite_Float)
   with
     Global => null,
     Pre    => Same_Size (Model, Node) and then Same_Shape (Node, Answer)
       and then Pool.Num_Vars = Model.Num_Vars
       and then State.Open < Pool.Max_Nodes,
     Post   => State.Open <= Pool.Max_Nodes
       and then State.Has_Point = State.Has_Point'Old
       and then State.Has_Ray = State.Has_Ray'Old
       and then State.Is_Unbounded = State.Is_Unbounded'Old,
     Contract_Cases =>
       (Is_Complete_With (Model, Node, Pool, State, Bound) =>
          Is_Complete (Model, Pool, State),
        others => True)
   is
      pragma Assertion_Policy (Ghost => Ignore, Assert => Ignore);
      Old_Pool  : constant Node_Pool := Pool with Ghost;
      Old_State : constant Search := State with Ghost;
      J         : Dimension;
      Split     : Finite_Float;
   begin
      Choose_Branch (Model, Node, Answer, J, Split);
      if J = 0 or else State.Open + 2 > Pool.Max_Nodes then
         State.Least := Long_Float'Min (State.Least, Bound);
         State.Is_Undecided := State.Is_Undecided or else J = 0;
         State.Was_Full := State.Was_Full or else J > 0;
         Steps.Lemma_Closed (Model, Node, Pool, Old_State, State, Bound);
         return;
      end if;
      Put_Node
        (Pool, State.Open + 1, J, Node.Lower, Node.Upper,
         Split + 1.0, Node.Upper (J), Bound);
      pragma Assert (Is_Same_Pool (Old_Pool, Pool, State.Open));
      Put_Node
        (Pool, State.Open + 2, J, Node.Lower, Node.Upper,
         Node.Lower (J), Split, Bound);
      pragma Assert (Is_Same_Pool (Old_Pool, Pool, State.Open));
      State.Open := State.Open + 2;
      Theorem_Split (Model, J, Split);
      Steps.Lemma_Branched
        (Model, Node, Old_Pool, Pool, Old_State, J, Split, Bound);
   end Branch;

   -----------
   -- Solve --
   -----------

   --  Uses the answer to the linear program of the node at hand, for which
   --  Floor was known to be a bound.
   procedure Examine
     (Model     : Mixed_Problem;
      Node      : in out Dense_Problem;
      Answer    : Solution;
      Pool      : in out Node_Pool;
      Result    : in out Mixed_Solution;
      State     : in out Search;
      Floor     : Finite_Float;
      Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Node) and then Same_Shape (Node, Answer)
       and then Pool.Num_Vars = Model.Num_Vars
       and then State.Open < Pool.Max_Nodes
       and then Result.Num_Vars = Model.Num_Vars
       and then not State.Is_Unbounded
       and then Is_Kept (Model, Result, State, Tolerance),
     Post   => State.Open <= Pool.Max_Nodes
       and then Result.Nodes = Result.Nodes'Old
       and then Result.Iterations = Result.Iterations'Old
       and then Is_Kept (Model, Result, State, Tolerance),
     Contract_Cases =>
       (Is_Complete_With (Model, Node, Pool, State, Floor)
          and then LP.Is_Proved (Node, Answer, Tolerance) =>
          Is_Complete (Model, Pool, State)
          and then Is_Node_Of (Model.Linear, Node),
        others => True)
   is
      pragma Assertion_Policy (Ghost => Ignore, Assert => Ignore);
      Bound : Finite_Float := Floor;
   begin
      case Answer.Status is
         when Infeasible_Verified =>
            Theorem_Empty_Node (Model, Node, Answer, Tolerance);

         when Optimal_Verified =>
            if not State.Has_Ray then
               Bound := Signed (Model.Linear.Sense, Answer.Dual_Bound);
               Theorem_Node_Bound (Model, Node, Answer, Tolerance);
               if State.Is_Whole then
                  Theorem_Whole_Bound (Model, Node.Lower, Node.Upper, Bound);
                  Bound := Long_Float'Ceiling (Bound);
               end if;
            end if;
            pragma Assert
              (if Is_Complete_With (Model, Node, Pool, State, Floor)
                 and then LP.Is_Proved (Node, Answer, Tolerance)
               then Is_Complete_With (Model, Node, Pool, State, Bound));
            Branch (Model, Node, Answer, Pool, State, Bound);

         when Unbounded_Verified =>
            --  The ray leaves variables with two bounds alone, and thus the
            --  whole numbers: it improves any feasible point. To find one,
            --  this node is the next one again, now without a cost.
            Theorem_No_Ray (Node, Answer.X, Answer.Ray, Tolerance);
            State.Has_Ray := True;
            State.Least := Finite_Float'First;
            Result.Ray := Answer.Ray;
            State.Is_Unbounded := State.Has_Point
              and then Certificates.Verify_Unbounded
                         (Model.Linear, Result.X, Result.Ray, Tolerance);
            State.Open := State.Open + 1;
            Node.Cost := [others => 0.0];

         when Iteration_Limit | Feasible_Suboptimal | Numerical_Difficulties
            | Invalid_Model | Nonconvex_Objective =>
            Branch (Model, Node, Answer, Pool, State, Bound);
      end case;
   end Examine;

   --  No point has a smaller value than this, as far as the search knows.
   function Least_Value (Pool : Node_Pool; State : Search) return Finite_Float
   with
     Global => null,
     Pre    => State.Open <= Pool.Max_Nodes,
     Post   => Least_Value'Result <= State.Least
       and then Least_Value'Result <= State.Best
       and then
       (for all K in 1 .. State.Open => Least_Value'Result <= Pool.Floor (K))
   is
      Least : Finite_Float := Long_Float'Min (State.Least, State.Best);
   begin
      for K in 1 .. State.Open loop
         Least := Long_Float'Min (Least, Pool.Floor (K));
         pragma Loop_Invariant (Least <= State.Least);
         pragma Loop_Invariant (Least <= State.Best);
         pragma Loop_Invariant
           (for all L in 1 .. K => Least <= Pool.Floor (L));
      end loop;
      return Least;
   end Least_Value;

   --  The best point is good enough, whatever the open nodes hold.
   function Is_Done
     (Model     : Mixed_Problem;
      Pool      : Node_Pool;
      Result    : Mixed_Solution;
      State     : Search;
      Tolerance : Tolerances) return Boolean
   is
     (State.Is_Unbounded
      or else
      (State.Has_Point
       and then
         Certificates.Verify_Gap
           (Model.Linear.Sense, Result.Objective,
            Signed (Model.Linear.Sense, Least_Value (Pool, State)),
            Tolerance.Gap)))
   with
     Global => null,
     Pre    => State.Open <= Pool.Max_Nodes;

   --  What the search has shown
   procedure Conclude
     (Model     : Mixed_Problem;
      Pool      : Node_Pool;
      Result    : in out Mixed_Solution;
      State     : Search;
      Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Result.Num_Vars = Model.Num_Vars
       and then Pool.Num_Vars = Model.Num_Vars
       and then State.Open <= Pool.Max_Nodes
       and then Is_Kept (Model, Result, State, Tolerance),
     Post   => Result.Nodes = Result.Nodes'Old
       and then Result.Iterations = Result.Iterations'Old
       and then Is_Proved (Model, Result, Tolerance),
     Contract_Cases =>
       (Is_Complete (Model, Pool, State) => Holds_For_All (Model, Result),
        others => True)
   is
      pragma Assertion_Policy (Ghost => Ignore);
      Least : Finite_Float;
   begin
      if State.Is_Unbounded then
         Result.Status := Unbounded_Verified;
         Result.Objective := 0.0;
         return;
      end if;
      Result.Ray := [others => 0.0];
      if State.Has_Point then
         Least := Least_Value (Pool, State);
         Result.Dual_Bound := Signed (Model.Linear.Sense, Least);
         Steps.Lemma_Bound (Model, Pool, State, Least, Result.Dual_Bound);
         Result.Status :=
           (if Is_Done (Model, Pool, Result, State, Tolerance)
            then Optimal_Verified else Feasible_Suboptimal);
      elsif State.Open > 0 or else State.Was_Full then
         Result.Status := Iteration_Limit;
      elsif State.Is_Undecided then
         Result.Status := Numerical_Difficulties;
      else
         Result.Status := Infeasible_Verified;
      end if;
   end Conclude;

   --  Is_Empty: there is no first node, since a variable has no value.
   procedure Open_First_Node
     (Model    : Mixed_Problem;
      Work     : in out Workspace;
      State    : out Search;
      Is_Empty : out Boolean)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Is_Valid (Model),
     Post   => State.Open <= Work.Max_Nodes
       and then not State.Has_Point and then not State.Is_Unbounded
       and then Work.Is_Stopped = Work.Is_Stopped'Old,
     Contract_Cases =>
       (Spec.Has_All_Bounds (Model.Linear) =>
          (if Is_Empty then Has_No_Solution (Model)
           else Is_On_Course (Model, Work, State)),
        others => True)
   is
      pragma Assertion_Policy (Ghost => Ignore);
   begin
      State := (others => <>);
      Load (Model, Work.Node, Work.Can_Rise, Is_Empty);
      if Is_Empty then
         Steps.Lemma_No_Node (Model, Work.Node);
         return;
      end if;
      State.Is_Whole := Has_Whole_Cost (Model);
      Put_Node
        (Work.Pool, 1, 1, Work.Node.Lower, Work.Node.Upper,
         Work.Node.Lower (1), Work.Node.Upper (1), Finite_Float'First);
      State.Open := 1;
      Steps.Lemma_First_Node (Model, Work.Node, Work.Pool, State);
   end Open_First_Node;

   --  A linear program that takes more pivots than this has gone astray: many
   --  times what any one needs. Its node is then split like one that rounding
   --  errors leave without an answer.
   function Most_Pivots (Node : Dense_Problem) return Positive is
     (1_000 + 20 * (Node.Num_Vars + Node.Num_Rows))
   with Global => null;

   --  Solves the linear program of a node in at most Most pivots, or goes on
   --  with it if Is_Halfway says so. Afterwards, that says whether it needs
   --  more of them.
   procedure Solve_Node
     (Node       : Dense_Problem;
      Simplex    : in out LP.Workspace;
      Answer     : in out Solution;
      Has_Basis  : in out Boolean;
      Is_Halfway : in out Boolean;
      Pivots     : in out Natural;
      Most       : Natural;
      Tolerance  : Tolerances)
   with
     Global => null,
     Pre    => Simplex.Num_Vars = Node.Num_Vars
       and then Simplex.Num_Rows = Node.Num_Rows
       and then Same_Shape (Node, Answer),
     Post   => Answer.Iterations <= Most
       and then LP.Is_Proved (Node, Answer, Tolerance)
   is
      Before : constant Natural :=
        (if Is_Halfway then Natural'Min (Pivots, Most_Pivots (Node)) else 0);
      Limit  : constant Natural :=
        Natural'Min (Most, Most_Pivots (Node) - Before);
   begin
      if Is_Halfway then
         LP.Continue (Node, Simplex, Answer, Limit, Tolerance);
      elsif Has_Basis then
         LP.Solve_Again (Node, Simplex, Answer, Limit, Tolerance);
      else
         --  The memory may still hold the basis of another problem.
         LP.Solve (Node, Simplex, Answer, Limit, Tolerance);
      end if;
      Has_Basis := True;
      Pivots := Before + Answer.Iterations;
      Is_Halfway := LP.Is_Stopped (Simplex)
        and then Pivots < Most_Pivots (Node);
   end Solve_Node;

   --  Closes the next node, or replaces it by smaller ones. Is_Paused: one of
   --  the limits came before that, and the node is still open.
   procedure Look_At_Node
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : in out Mixed_Solution;
      State          : in out Search;
      Max_Solves     : Natural;
      Max_Iterations : Natural;
      Tolerance      : Tolerances;
      Is_Paused      : out Boolean)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then State.Open in 1 .. Work.Max_Nodes
       and then not State.Is_Unbounded
       and then Result.Nodes <= Max_Solves
       and then Result.Iterations <= Max_Iterations
       and then Is_Kept (Model, Result, State, Tolerance),
     Post   => State.Open <= Work.Max_Nodes
       and then Result.Nodes <= Max_Solves
       and then Result.Iterations <= Max_Iterations
       and then
       (if Is_Paused then State = State'Old
        elsif Result.Nodes = Result.Nodes'Old then State.Open < State.Open'Old
        else Result.Nodes > Result.Nodes'Old)
       and then Is_Kept (Model, Result, State, Tolerance),
     Contract_Cases =>
       (Is_On_Course (Model, Work, State) =>
          Is_On_Course (Model, Work, State),
        others => True)
   is
      pragma Assertion_Policy (Ghost => Ignore);
      Floor     : constant Finite_Float := Work.Pool.Floor (State.Open);
      Is_Far    : constant Boolean := not State.Has_Point
        or else not Is_Near (State.Best, Floor, Tolerance.Gap);
      Row       : Dimension := 0;
      Old_Node  : constant Dense_Problem := Work.Node with Ghost;
      Old_State : Search with Ghost;
   begin
      Is_Paused := False;
      Take_Node (Work.Pool, State.Open, Work.Node.Lower, Work.Node.Upper);
      Steps.Lemma_Other_Bounds (Model.Linear, Old_Node, Work.Node);
      if Is_Far and then not Work.Is_Halfway then
         Find_Broken_Row (Model, Work.Node, Tolerance, Row);
      end if;
      if Is_Far and then Row = 0 then
         if Result.Nodes < Max_Solves then
            Solve_Node
              (Work.Node, Work.Simplex, Work.Answer, Work.Has_Basis,
               Work.Is_Halfway, Work.Pivots,
               Max_Iterations - Result.Iterations, Tolerance);
            Result.Iterations := Result.Iterations + Work.Answer.Iterations;
            Is_Paused := Work.Is_Halfway;
         else
            Is_Paused := True;
         end if;
         if Is_Paused then
            return;
         end if;
         Result.Nodes := Result.Nodes + 1;
      end if;

      Steps.Lemma_Taken (Model, Work.Node, Work.Pool, State);
      State.Open := State.Open - 1;
      Old_State := State;
      if not Is_Far then
         State.Least := Long_Float'Min (State.Least, Floor);
         Steps.Lemma_Closed
           (Model, Work.Node, Work.Pool, Old_State, State, Floor);
      elsif Row > 0 then
         Theorem_Broken_Row (Model, Work.Node, Row);
      else
         if Work.Answer.Status = Optimal_Verified then
            Try_Points
              (Model, Work.Node, Work.Answer, Work.Can_Rise, Work.Point,
               Result, State, Tolerance);
            Steps.Lemma_New_Point
              (Model, Work.Node, Work.Pool, Old_State, State, Floor);
         end if;
         if not State.Is_Unbounded then
            Examine
              (Model, Work.Node, Work.Answer, Work.Pool, Result, State, Floor,
               Tolerance);
         end if;
      end if;
   end Look_At_Node;

   --  Looks at one node after another, from the state From on, until the
   --  answer is known or a limit ends the call. Work keeps what the next one
   --  needs to go on.
   procedure Go_On
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : in out Mixed_Solution;
      From           : Search;
      Max_Solves     : Natural;
      Max_Iterations : Natural;
      Tolerance      : Tolerances)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars
       and then From.Open <= Work.Max_Nodes
       and then Result.Nodes = 0 and then Result.Iterations = 0
       and then Is_Kept (Model, Result, From, Tolerance),
     Post   => Result.Nodes <= Max_Solves
       and then Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then
         (if Work.Is_Stopped
          then Result.Status in Feasible_Suboptimal | Iteration_Limit),
     Contract_Cases =>
       (Is_On_Course (Model, Work, From) =>
          Holds_For_All (Model, Result) and then Is_Search_Of (Model, Work),
        others => True)
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
      Was_On_Course : constant Boolean := Is_On_Course (Model, Work, From)
      with Ghost;
      State     : Search := From;
      Is_Paused : Boolean := False;
   begin
      while State.Open > 0
        and then not Is_Done (Model, Work.Pool, Result, State, Tolerance)
      loop
         pragma Loop_Invariant (State.Open <= Work.Max_Nodes);
         pragma Loop_Invariant (Result.Nodes <= Max_Solves);
         pragma Loop_Invariant (Result.Iterations <= Max_Iterations);
         pragma Loop_Invariant (Is_Kept (Model, Result, State, Tolerance));
         pragma Loop_Invariant
           (if Was_On_Course then Is_On_Course (Model, Work, State));
         pragma Loop_Variant
           (Increases => Result.Nodes, Decreases => State.Open);
         Look_At_Node
           (Model, Work, Result, State, Max_Solves, Max_Iterations, Tolerance,
            Is_Paused);
         exit when Is_Paused;
      end loop;
      if Is_Paused then
         Work.State := State;
         Work.Best := Result;
      end if;
      Conclude (Model, Work.Pool, Result, State, Tolerance);
      pragma Assert (if Was_On_Course then Holds_For_All (Model, Result));
      Work.Is_Stopped := Is_Paused
        and then Result.Status in Feasible_Suboptimal | Iteration_Limit;
   end Go_On;

   procedure Solve
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural := 100_000;
      Max_Iterations : Natural := Natural'Last;
      Tolerance      : Tolerances := Default_Tolerances)
   is
      State    : Search;
      Is_Empty : Boolean;
   begin
      Clear (Result);
      Work.Is_Stopped := False;
      Work.Has_Basis := False;
      Work.Is_Halfway := False;
      if not Is_Valid (Model) then
         return;
      end if;
      Work.Is_Integer := Model.Is_Integer;
      Work.Cost := Model.Linear.Cost;
      Work.Lower := Model.Linear.Lower;
      Work.Upper := Model.Linear.Upper;
      Work.Tolerance := Tolerance;
      Open_First_Node (Model, Work, State, Is_Empty);
      if Is_Empty then
         Result.Status := Infeasible_Verified;
         return;
      end if;
      Go_On
        (Model, Work, Result, State, Max_Solves, Max_Iterations, Tolerance);
   end Solve;

   --  A limit ended the search for this very problem, and the best point is as
   --  good as it was then.
   function Can_Go_On
     (Model : Mixed_Problem; Work : Workspace; Tolerance : Tolerances)
      return Boolean
   is
     (Work.Is_Stopped
      and then Work.State.Open in 1 .. Work.Max_Nodes
      and then not Work.State.Is_Unbounded
      and then Work.Tolerance = Tolerance
      and then Work.Is_Integer = Model.Is_Integer
      and then Work.Cost = Model.Linear.Cost
      and then Work.Lower = Model.Linear.Lower
      and then Work.Upper = Model.Linear.Upper
      and then Work.Node.Sense = Model.Linear.Sense
      and then Work.Node.Row_Min = Model.Linear.Row_Min
      and then Work.Node.Row_Max = Model.Linear.Row_Max
      and then Work.Node.A = Model.Linear.A
      and then
        (if Work.State.Has_Point
         then Is_Feasible_Point
                (Model, Work.Best.X, Work.Best.Objective, Tolerance)))
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows;

   procedure Continue
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural := 100_000;
      Max_Iterations : Natural := Natural'Last;
      Tolerance      : Tolerances := Default_Tolerances)
   is
      State : constant Search := Work.State;
   begin
      if Can_Go_On (Model, Work, Tolerance) then
         Result := Work.Best;
         Result.Nodes := 0;
         Result.Iterations := 0;
         Go_On
           (Model, Work, Result, State, Max_Solves, Max_Iterations,
            Tolerance);
      else
         Solve (Model, Work, Result, Max_Solves, Max_Iterations, Tolerance);
      end if;
   end Continue;

   ------------------------------
   -- Problems of common kinds --
   ------------------------------

   --  They all start from this one: whole numbers from 0 to Most that cost
   --  nothing, and rows with neither entries nor bounds.
   procedure Set_Plain
     (Sense : Objective_Sense;
      Most  : Bound_Float;
      Model : out Mixed_Problem)
   with
     Global => null,
     Post   => Model.Linear.Sense = Sense
       and then
       (for all J in 1 .. Model.Num_Vars =>
          Model.Is_Integer (J)
          and then Model.Linear.Cost (J) = 0.0
          and then Model.Linear.Lower (J) = 0.0
          and then Model.Linear.Upper (J) = Most)
       and then
       (for all I in 1 .. Model.Num_Rows =>
          Model.Linear.Row_Min (I) = -Infinity_Bound
          and then Model.Linear.Row_Max (I) = Infinity_Bound
          and then
          (for all J in 1 .. Model.Num_Vars => Model.Linear.A (I, J) = 0.0))
   is
   begin
      Model.Is_Integer := [others => True];
      Model.Linear.Sense := Sense;
      Model.Linear.Cost := [others => 0.0];
      Model.Linear.Lower := [others => 0.0];
      Model.Linear.Upper := [others => Most];
      Model.Linear.A := [others => [others => 0.0]];
      Model.Linear.Row_Min := [others => -Infinity_Bound];
      Model.Linear.Row_Max := [others => Infinity_Bound];
   end Set_Plain;

   --------------
   -- Knapsack --
   --------------

   procedure Set_Knapsack
     (Value, Weight : Coeff_Vector;
      Copies        : Match_Vector;
      Capacity      : Coeff_Float;
      Model         : out Mixed_Problem)
   is
   begin
      Set_Plain (Maximize, 0.0, Model);
      Model.Linear.Cost := Value;
      Model.Linear.Row_Max (1) := Capacity;
      for J in 1 .. Model.Num_Vars loop
         Model.Linear.Upper (J) := Long_Float (Copies (J));
         Model.Linear.A (1, J) := Weight (J);
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Model.Linear.Upper (K) = Long_Float (Copies (K))
              and then Model.Linear.A (1, K) = Weight (K));
      end loop;
   end Set_Knapsack;

   --------------------
   -- Lot assignment --
   --------------------

   --  C and A have a column for each choice.
   function Have_Columns
     (Cost, Load : Matrix; C : Coeff_Vector; A : Matrix) return Boolean
   is
     (Cost'First (1) = 1 and then Cost'First (2) = 1
      and then Load'First (1) = 1 and then Load'First (2) = 1
      and then Load'Last (1) = Cost'Last (1)
      and then Load'Last (2) = Cost'Last (2)
      and then Cost'Last (1) in Index and then Cost'Last (2) in Index
      and then Cost'Last (1) <= Max_Dimension / Cost'Last (2)
      and then C'First = 1 and then A'First (1) = 1 and then A'First (2) = 1
      and then C'Last = Cost'Last (1) * Cost'Last (2)
      and then A'Last (2) = C'Last)
   with
     Ghost,
     Global => null;

   --  The columns of the first Lots lots are the first Lots * Lines.
   procedure Lemma_First_Choices (Lines : Index; Lots : Dimension)
   with
     Ghost,
     Global => null,
     Pre    => Lots <= Max_Dimension / Lines,
     Post   =>
       (for all Lot in 1 .. Lots =>
          (for all Line in 1 .. Lines =>
             Choice (Lines, Lot, Line) <= Lots * Lines))
   is
   begin
      for Lot in 1 .. Lots loop
         pragma Assert (Lot * Lines <= Lots * Lines);
         pragma Loop_Invariant
           (for all K in 1 .. Lot =>
              (for all Line in 1 .. Lines =>
                 Choice (Lines, K, Line) <= Lots * Lines));
      end loop;
   end Lemma_First_Choices;

   --  A column that does not change stays right.
   procedure Lemma_Choice_Stays
     (Cost, Load   : Matrix;
      Old_C, C     : Coeff_Vector;
      Old_A, A     : Matrix;
      Lot, Line, J : Index)
   with
     Ghost,
     Global => null,
     Pre    => Have_Columns (Cost, Load, Old_C, Old_A)
       and then Have_Columns (Cost, Load, C, A)
       and then Old_A'Last (1) = A'Last (1)
       and then Lot <= Cost'Last (1) and then Line <= Cost'Last (2)
       and then J <= C'Last and then C (J) = Old_C (J)
       and then (for all I in A'Range (1) => A (I, J) = Old_A (I, J))
       and then Is_Choice (Cost, Load, Old_C, Old_A, Lot, Line, J),
     Post   => Is_Choice (Cost, Load, C, A, Lot, Line, J)
   is
   begin
      null;
   end Lemma_Choice_Stays;

   --  So do those of the first Lots lots.
   procedure Lemma_Choices_Stay
     (Cost, Load : Matrix;
      Old_C, C   : Coeff_Vector;
      Old_A, A   : Matrix;
      Lots       : Dimension)
   with
     Ghost,
     Global => null,
     Pre    => Have_Columns (Cost, Load, Old_C, Old_A)
       and then Have_Columns (Cost, Load, C, A)
       and then Old_A'Last (1) = A'Last (1) and then Lots <= Cost'Last (1)
       and then
       (for all J in 1 .. Lots * Cost'Last (2) => C (J) = Old_C (J))
       and then
       (for all I in A'Range (1) =>
          (for all J in 1 .. Lots * Cost'Last (2) => A (I, J) = Old_A (I, J)))
       and then
       (for all Lot in 1 .. Lots =>
          (for all Line in Cost'Range (2) =>
             Is_Choice
               (Cost, Load, Old_C, Old_A, Lot, Line,
                Choice (Cost'Last (2), Lot, Line)))),
     Post   =>
       (for all Lot in 1 .. Lots =>
          (for all Line in Cost'Range (2) =>
             Is_Choice
               (Cost, Load, C, A, Lot, Line,
                Choice (Cost'Last (2), Lot, Line))))
   is
      Lines : constant Index := Cost'Last (2);
   begin
      Lemma_First_Choices (Lines, Lots);
      for Lot in 1 .. Lots loop
         for Line in 1 .. Lines loop
            Lemma_Choice_Stays
              (Cost, Load, Old_C, C, Old_A, A, Lot, Line,
               Choice (Lines, Lot, Line));
            pragma Loop_Invariant
              (for all L in 1 .. Line =>
                 Is_Choice
                   (Cost, Load, C, A, Lot, L, Choice (Lines, Lot, L)));
         end loop;
         pragma Loop_Invariant
           (for all K in 1 .. Lot =>
              (for all Line in 1 .. Lines =>
                 Is_Choice
                   (Cost, Load, C, A, K, Line, Choice (Lines, K, Line))));
      end loop;
   end Lemma_Choices_Stay;

   --  Adds the columns of Lot to those of the lots before it.
   procedure Add_Choices
     (Cost, Load : Matrix;
      Lot        : Index;
      C          : in out Coeff_Vector;
      A          : in out Matrix)
   with
     Global => null,
     Pre    => Have_Columns (Cost, Load, C, A) and then Lot <= Cost'Last (1)
       and then
       (for all K in 1 .. Lot - 1 =>
          (for all Line in Cost'Range (2) =>
             Is_Choice
               (Cost, Load, C, A, K, Line,
                Choice (Cost'Last (2), K, Line)))),
     Post   =>
       (for all K in 1 .. Lot =>
          (for all Line in Cost'Range (2) =>
             Is_Choice
               (Cost, Load, C, A, K, Line,
                Choice (Cost'Last (2), K, Line))))
   is
      Lines : constant Index := Cost'Last (2);
      Start : constant Dimension := (Lot - 1) * Lines;
      Old_C : constant Coeff_Vector := C with Ghost;
      Old_A : constant Matrix := A with Ghost;
   begin
      for Line in 1 .. Lines loop
         C (Start + Line) := Cost (Lot, Line);
         for I in A'Range (1) loop
            A (I, Start + Line) :=
              (if I = Lot then 1.0
               elsif I = Cost'Last (1) + Line then Load (Lot, Line)
               else 0.0);
            pragma Loop_Invariant
              (for all K in 1 .. I =>
                 A (K, Start + Line) =
                   (if K = Lot then 1.0
                    elsif K = Cost'Last (1) + Line then Load (Lot, Line)
                    else 0.0));
         end loop;
         pragma Loop_Invariant (for all J in 1 .. Start => C (J) = Old_C (J));
         pragma Loop_Invariant
           (for all K in A'Range (1) =>
              (for all J in 1 .. Start => A (K, J) = Old_A (K, J)));
         pragma Loop_Invariant
           (for all L in 1 .. Line =>
              Is_Choice (Cost, Load, C, A, Lot, L, Start + L));
      end loop;
      Lemma_Choices_Stay (Cost, Load, Old_C, C, Old_A, A, Lot - 1);
   end Add_Choices;

   --  The columns of all lots
   procedure Set_Choices
     (Cost, Load : Matrix; C : in out Coeff_Vector; A : in out Matrix)
   with
     Global => null,
     Pre    => Have_Columns (Cost, Load, C, A),
     Post   =>
       (for all Lot in Cost'Range (1) =>
          (for all Line in Cost'Range (2) =>
             Is_Choice
               (Cost, Load, C, A, Lot, Line,
                Choice (Cost'Last (2), Lot, Line))))
   is
   begin
      for Lot in Cost'Range (1) loop
         pragma Loop_Invariant
           (for all K in 1 .. Lot - 1 =>
              (for all Line in Cost'Range (2) =>
                 Is_Choice
                   (Cost, Load, C, A, K, Line,
                    Choice (Cost'Last (2), K, Line))));
         Add_Choices (Cost, Load, Lot, C, A);
      end loop;
   end Set_Choices;

   procedure Set_Lot_Assignment
     (Cost, Load : Matrix;
      Capacity   : Coeff_Vector;
      Model      : out Mixed_Problem)
   is
      Lots  : constant Index := Cost'Last (1);
      Lines : constant Index := Cost'Last (2);
   begin
      Set_Plain (Minimize, 1.0, Model);
      Set_Choices (Cost, Load, Model.Linear.Cost, Model.Linear.A);
      for Lot in 1 .. Lots loop
         Model.Linear.Row_Min (Lot) := 1.0;
         Model.Linear.Row_Max (Lot) := 1.0;
         pragma Loop_Invariant
           (for all K in 1 .. Lot =>
              Model.Linear.Row_Min (K) = 1.0
              and then Model.Linear.Row_Max (K) = 1.0);
      end loop;
      for Line in 1 .. Lines loop
         Model.Linear.Row_Max (Lots + Line) := Capacity (Line);
         pragma Loop_Invariant
           (for all Lot in 1 .. Lots => Model.Linear.Row_Max (Lot) = 1.0);
         pragma Loop_Invariant
           (for all L in 1 .. Line =>
              Model.Linear.Row_Max (Lots + L) = Capacity (L));
      end loop;
   end Set_Lot_Assignment;

   -------------------
   -- Cutting stock --
   -------------------

   --  What one piece takes, with its cut
   function Size (Pieces : Length_Vector; Kerf : Kerf_Width; P : Positive)
      return Int64
   is
     (Int64 (Pieces (P)) + Int64 (Kerf))
   with
     Global => null,
     Pre    => P in Pieces'Range;

   --  Rows 1 .. Last of both tables are the same.
   function Same_Rows (A, B : Pattern_Table; Last : Natural) return Boolean is
     (for all K in 1 .. Last =>
        (for all P in A'Range (2) => A (K, P) = B (K, P)))
   with
     Ghost,
     Global => null,
     Pre    => A'First (1) = 1 and then B'First (1) = 1
       and then A'First (2) = 1 and then B'First (2) = 1
       and then Last <= A'Last (1) and then Last <= B'Last (1)
       and then A'Last (2) = B'Last (2);

   --  No pattern in rows 1 .. Last takes more than Room.
   function Are_Cut
     (Patterns : Pattern_Table;
      Pieces   : Length_Vector;
      Kerf     : Kerf_Width;
      Room     : Int64;
      Last     : Natural) return Boolean
   is
     (for all K in 1 .. Last =>
        Used_Length (Patterns, Pieces, Kerf, K, Pieces'Last) <= Big (Room))
   with
     Ghost,
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Last <= Patterns'Last (1)
       and then Patterns'Last (2) = Pieces'Last;

   procedure Lemma_Same_Length
     (A, B   : Pattern_Table;
      Pieces : Length_Vector;
      Kerf   : Kerf_Width;
      K, L   : Positive;
      Last   : Dimension)
   with
     Ghost,
     Global => null,
     Pre    => Pieces'First = 1
       and then A'First (2) = 1 and then B'First (2) = 1
       and then K in A'Range (1) and then L in B'Range (1)
       and then Last <= Pieces'Last
       and then Last <= A'Last (2) and then Last <= B'Last (2)
       and then (for all P in 1 .. Last => A (K, P) = B (L, P)),
     Post   => Used_Length (A, Pieces, Kerf, K, Last)
       = Used_Length (B, Pieces, Kerf, L, Last)
   is
   begin
      for P in 1 .. Last loop
         pragma Loop_Invariant
           (Used_Length (A, Pieces, Kerf, K, P)
              = Used_Length (B, Pieces, Kerf, L, P));
      end loop;
   end Lemma_Same_Length;

   procedure Lemma_Still_Cut
     (A, B   : Pattern_Table;
      Pieces : Length_Vector;
      Kerf   : Kerf_Width;
      Room   : Int64;
      Last   : Dimension)
   with
     Ghost,
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then A'First (1) = 1 and then B'First (1) = 1
       and then A'First (2) = 1 and then B'First (2) = 1
       and then Last <= A'Last (1) and then Last <= B'Last (1)
       and then A'Last (2) = Pieces'Last and then B'Last (2) = Pieces'Last
       and then Same_Rows (A, B, Last)
       and then Are_Cut (A, Pieces, Kerf, Room, Last),
     Post   => Are_Cut (B, Pieces, Kerf, Room, Last)
   is
   begin
      for K in 1 .. Last loop
         Lemma_Same_Length (A, B, Pieces, Kerf, K, K, Pieces'Last);
         pragma Loop_Invariant (Are_Cut (B, Pieces, Kerf, Room, K));
      end loop;
   end Lemma_Still_Cut;

   --  The last row takes as many as fit of piece From, then of the next one,
   --  and so on.
   procedure Fill
     (Pieces   : Length_Vector;
      Kerf     : Kerf_Width;
      Patterns : in out Pattern_Table;
      From     : Positive;
      Room     : Int64;
      Rest     : in out Int64)
   with
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Patterns'Last (1) in Index
       and then Patterns'Last (2) = Pieces'Last
       and then From in Pieces'Range and then Rest in 0 .. Room
       and then
         Used_Length (Patterns, Pieces, Kerf, Patterns'Last (1), From - 1)
           + Big (Rest) = Big (Room),
     Post   => Rest in 0 .. Room
       and then
         Used_Length
           (Patterns, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
           + Big (Rest) = Big (Room)
       and then Same_Rows (Patterns'Old, Patterns, Patterns'Last (1) - 1)
   is
      Row  : constant Index := Patterns'Last (1);
      Fits : Int64;
   begin
      for P in From .. Pieces'Last loop
         pragma Loop_Invariant (Rest in 0 .. Room);
         pragma Loop_Invariant
           (Used_Length (Patterns, Pieces, Kerf, Row, P - 1) + Big (Rest)
              = Big (Room));
         Fits := Int64'Min
           (Int64 (Count'Last), Rest / Size (Pieces, Kerf, P));
         declare
            Last_One : constant Pattern_Table := Patterns with Ghost;
         begin
            Patterns (Row, P) := Count (Fits);
            Lemma_Same_Length
              (Last_One, Patterns, Pieces, Kerf, Row, Row, P - 1);
         end;
         Rest := Rest - Fits * Size (Pieces, Kerf, P);
      end loop;
   end Fill;

   --  Row Last + 1 becomes the same as the last one.
   procedure Keep_Pattern
     (Pieces   : Length_Vector;
      Kerf     : Kerf_Width;
      Patterns : in out Pattern_Table;
      Room     : Int64;
      Last     : in out Dimension)
   with
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Patterns'Last (1) in Index
       and then Patterns'Last (2) = Pieces'Last
       and then Last < Patterns'Last (1) - 1
       and then Are_Cut (Patterns, Pieces, Kerf, Room, Last)
       and then
         Used_Length
           (Patterns, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
         <= Big (Room),
     Post   => Last = Last'Old + 1
       and then Are_Cut (Patterns, Pieces, Kerf, Room, Last)
       and then
         Used_Length
           (Patterns, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
         = Used_Length
             (Patterns'Old, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
   is
      Row    : constant Index := Patterns'Last (1);
      Before : constant Pattern_Table := Patterns with Ghost;
   begin
      for P in Pieces'Range loop
         Patterns (Last + 1, P) := Patterns (Row, P);
         pragma Loop_Invariant
           (for all Q in 1 .. P =>
              Patterns (Last + 1, Q) = Before (Row, Q));
      end loop;
      Lemma_Still_Cut (Before, Patterns, Pieces, Kerf, Room, Last);
      Lemma_Same_Length
        (Before, Patterns, Pieces, Kerf, Row, Last + 1, Pieces'Last);
      Lemma_Same_Length
        (Before, Patterns, Pieces, Kerf, Row, Row, Pieces'Last);
      Last := Last + 1;
   end Keep_Pattern;

   --  The patterns follow each other as words in a dictionary do, from the
   --  last one to the first. The last row goes on to the next one that is
   --  full for the last piece: one less of the last piece that others can
   --  take the place of, and those as they fit.
   procedure Go_On
     (Pieces   : Length_Vector;
      Kerf     : Kerf_Width;
      Patterns : in out Pattern_Table;
      Room     : Int64;
      Rest     : in out Int64;
      Is_End   : out Boolean)
   with
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Patterns'Last (1) in Index
       and then Patterns'Last (2) = Pieces'Last
       and then Room <= 2 * 10 ** 9 and then Rest in 0 .. Room
       and then
         Used_Length
           (Patterns, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
           + Big (Rest) = Big (Room),
     Post   => Rest in 0 .. Room
       and then
       (if not Is_End
        then Used_Length
               (Patterns, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
               + Big (Rest) = Big (Room))
       and then Same_Rows (Patterns'Old, Patterns, Patterns'Last (1) - 1)
   is
      Row    : constant Index := Patterns'Last (1);
      Before : constant Pattern_Table := Patterns with Ghost;
      Next   : Dimension := Pieces'Last;
      Taken  : Int64;
   begin
      Taken := Int64 (Patterns (Row, Next)) * Size (Pieces, Kerf, Next);
      Rest := Rest + Taken;
      Next := Next - 1;
      while Next > 0 and then Patterns (Row, Next) = 0 loop
         pragma Loop_Invariant (Next < Pieces'Last);
         pragma Loop_Invariant
           (Used_Length (Patterns, Pieces, Kerf, Row, Next) + Big (Rest)
              = Big (Room));
         pragma Loop_Variant (Decreases => Next);
         Next := Next - 1;
      end loop;
      Is_End := Next = 0;
      if Is_End then
         return;
      end if;
      Patterns (Row, Next) := Patterns (Row, Next) - 1;
      Lemma_Same_Length (Before, Patterns, Pieces, Kerf, Row, Row, Next - 1);
      Rest := Rest + Size (Pieces, Kerf, Next);
      Fill (Pieces, Kerf, Patterns, Next + 1, Room, Rest);
   end Go_On;

   procedure Make_Patterns
     (Stock     : Length;
      Pieces    : Length_Vector;
      Kerf      : Kerf_Width;
      Patterns  : out Pattern_Table;
      Last      : out Dimension;
      Is_All    : out Boolean;
      Max_Steps : Natural := 1_000_000)
   is
      Room     : constant Int64 := Int64 (Stock) + Int64 (Kerf);
      Rest     : Int64 := Room;
      Smallest : Int64 := Int64'Last;
      Is_End   : Boolean;
   begin
      Patterns := [others => [others => 0]];
      Last := 0;
      Is_All := False;
      for P in Pieces'Range loop
         Smallest := Int64'Min (Smallest, Size (Pieces, Kerf, P));
         pragma Loop_Invariant (Smallest >= 1);
      end loop;
      Fill (Pieces, Kerf, Patterns, 1, Room, Rest);
      for Step in 1 .. Max_Steps loop
         pragma Loop_Invariant (Last < Patterns'Last (1));
         pragma Loop_Invariant (Rest in 0 .. Room);
         pragma Loop_Invariant (Are_Cut (Patterns, Pieces, Kerf, Room, Last));
         pragma Loop_Invariant
           (Used_Length
              (Patterns, Pieces, Kerf, Patterns'Last (1), Pieces'Last)
              + Big (Rest) = Big (Room));
         if Rest < Smallest and then Rest < Room then
            if Last = Patterns'Last (1) - 1 then
               return;
            end if;
            Keep_Pattern (Pieces, Kerf, Patterns, Room, Last);
         end if;
         declare
            Before : constant Pattern_Table := Patterns with Ghost;
         begin
            Go_On (Pieces, Kerf, Patterns, Room, Rest, Is_End);
            Lemma_Still_Cut (Before, Patterns, Pieces, Kerf, Room, Last);
         end;
         if Is_End then
            Is_All := Room / Smallest <= Int64 (Count'Last);
            return;
         end if;
      end loop;
   end Make_Patterns;

   function Most_Uses
     (Patterns : Pattern_Table; Demand : Count_Vector; K : Positive)
      return Count
   is
      Most : Count := 0;
      Uses : Count;
   begin
      for P in Demand'Range loop
         if Patterns (K, P) > 0 then
            Uses := (Demand (P) + Patterns (K, P) - 1) / Patterns (K, P);
            Most := Natural'Max (Most, Uses);
         end if;
         pragma Loop_Invariant
           (for all Q in 1 .. P =>
              (if Patterns (K, Q) > 0
               then Int64 (Most) * Int64 (Patterns (K, Q))
                      >= Int64 (Demand (Q))));
      end loop;
      return Most;
   end Most_Uses;

   procedure Set_Cutting_Stock
     (Patterns : Pattern_Table;
      Demand   : Count_Vector;
      Model    : out Mixed_Problem)
   is
   begin
      Set_Plain (Minimize, 0.0, Model);
      Model.Linear.Cost := [others => 1.0];
      for P in Demand'Range loop
         Model.Linear.Row_Min (P) := Long_Float (Demand (P));
         for K in 1 .. Model.Num_Vars loop
            Model.Linear.A (P, K) := Long_Float (Patterns (K, P));
            pragma Loop_Invariant
              (for all L in 1 .. K =>
                 Model.Linear.A (P, L) = Long_Float (Patterns (L, P)));
         end loop;
         pragma Loop_Invariant
           (for all Q in 1 .. P =>
              Model.Linear.Row_Min (Q) = Long_Float (Demand (Q)));
         pragma Loop_Invariant
           (for all Q in 1 .. P =>
              (for all L in 1 .. Model.Num_Vars =>
                 Model.Linear.A (Q, L) = Long_Float (Patterns (L, Q))));
      end loop;
      for K in 1 .. Model.Num_Vars loop
         Model.Linear.Upper (K) :=
           Long_Float (Most_Uses (Patterns, Demand, K));
         pragma Loop_Invariant
           (for all L in 1 .. K =>
              Model.Linear.Upper (L)
                = Long_Float (Most_Uses (Patterns, Demand, L)));
      end loop;
   end Set_Cutting_Stock;

end Optimization.MIP;
