pragma Ada_2022;

with Optimization.Linalg;

package body Optimization.MIP
  with SPARK_Mode
is
   use Optimization.Linalg;

   --  Inside the search, objective values have the signs of a minimization.

   type Search is record
      --  Nodes 1 .. Open of the pool still have to be looked at.
      Open : Dimension := 0;

      --  Result.X is a feasible point, and Best its objective value.
      Has_Point : Boolean := False;
      Best      : Finite_Float := Finite_Float'Last;

      --  No point of the nodes that were closed has a smaller value.
      Least : Finite_Float := Finite_Float'Last;

      --  Some nodes were closed without knowing what is in them: because
      --  their linear programs took too many steps, or for other reasons.
      Is_Stopped   : Boolean := False;
      Is_Undecided : Boolean := False;

      --  The value of every point is a whole number.
      Is_Whole : Boolean := False;

      --  Result.Ray improves every point without end; the search is only for
      --  a feasible one. Is_Unbounded: it was found.
      Has_Ray      : Boolean := False;
      Is_Unbounded : Boolean := False;
   end record;

   function Same_Size (Model : Mixed_Problem; Work : Workspace) return Boolean
   is
     (Work.Num_Vars = Model.Num_Vars and then Work.Num_Rows = Model.Num_Rows)
   with Global => null;

   --  What Result holds of the search is right.
   function Is_Kept
     (Model  : Mixed_Problem;
      Result : Mixed_Solution;
      State  : Search;
      Slack  : Tolerances) return Boolean
   is
     ((if State.Has_Point
       then Is_Feasible_Point (Model, Result.X, Result.Objective, Slack))
      and then
      (if State.Is_Unbounded
       then State.Has_Point
         and then
           Certificates.Verify_Unbounded
             (Model.Linear, Result.X, Result.Ray, Slack)))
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

   -----------------------
   -- The pool of nodes --
   -----------------------

   --  Node K is the box of the problem at hand, but with Low .. High for
   --  variable J. No node is empty.
   procedure Put_Node
     (Work      : in out Workspace;
      K, J      : Index;
      Low, High : Bound_Float;
      Floor     : Finite_Float)
   with
     Global => null,
     Pre    => K <= Work.Max_Nodes and then J <= Work.Num_Vars
       and then Low <= High,
     Post   => Work.Node.Lower (J) = Work.Node.Lower (J)'Old
   is
   begin
      for V in 1 .. Work.Num_Vars loop
         Work.Low (K, V) := Work.Node.Lower (V);
         Work.High (K, V) := Work.Node.Upper (V);
      end loop;
      Work.Low (K, J) := Low;
      Work.High (K, J) := High;
      Work.Floor (K) := Floor;
   end Put_Node;

   --  Node K is the problem at hand.
   procedure Take_Node (Work : in out Workspace; K : Index)
   with
     Global => null,
     Pre    => K <= Work.Max_Nodes
   is
   begin
      for V in 1 .. Work.Num_Vars loop
         Work.Node.Lower (V) := Work.Low (K, V);
         Work.Node.Upper (V) := Work.High (K, V);
      end loop;
   end Take_Node;

   --  The box of all points, with whole numbers as the bounds of variables
   --  that must be one
   procedure Load
     (Model    : Mixed_Problem;
      Work     : in out Workspace;
      Is_Empty : out Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Valid (Model),
     Post   => Is_Empty
       = (for some J in 1 .. Model.Num_Vars =>
            Work.Node.Lower (J) > Work.Node.Upper (J))
   is
      Low, High : Bound_Float;
   begin
      Is_Empty := False;
      Work.Node := Model.Linear;
      for J in 1 .. Model.Num_Vars loop
         if Model.Is_Integer (J) then
            Low := Long_Float'Ceiling (Model.Linear.Lower (J));
            High := Long_Float'Floor (Model.Linear.Upper (J));
            Is_Empty := Is_Empty or else Low > High;
            Work.Node.Lower (J) := Low;
            Work.Node.Upper (J) := High;
         end if;
         Work.Can_Rise (J) :=
           (for all I in 1 .. Model.Num_Rows =>
              (if Model.Linear.A (I, J) > 0.0
               then not Has_Upper (Model.Linear.Row_Max (I))
               elsif Model.Linear.A (I, J) < 0.0
               then not Has_Lower (Model.Linear.Row_Min (I))));
         pragma Loop_Invariant
           (Is_Empty
              = (for some K in 1 .. J =>
                   Work.Node.Lower (K) > Work.Node.Upper (K)));
         pragma Loop_Invariant
           (for all K in J + 1 .. Model.Num_Vars =>
              Work.Node.Lower (K) <= Work.Node.Upper (K));
      end loop;
   end Load;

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

   -----------------------
   -- Points and bounds --
   -----------------------

   --  A point no better than Bound does not improve on Best by more than half
   --  of what Verify_Gap accepts. So the gap at the end, where Best may be
   --  smaller, is small enough as well.
   function Is_Near
     (Best, Bound : Finite_Float; Slack : Tolerance) return Boolean
   is
     (Best - Bound <= 0.5 * Slack * Long_Float'Max (1.0, abs Bound))
   with Global => null;

   function Within_Node
     (Work : Workspace; J : Index; X : Finite_Float) return Finite_Float
   is
     (Long_Float'Max
        (Work.Node.Lower (J), Long_Float'Min (Work.Node.Upper (J), X)))
   with
     Global => null,
     Pre    => J <= Work.Num_Vars;

   --  The numbers of the linear program that must be whole differ from whole
   --  ones by up to this if only rounding errors are to blame.
   Noise : constant := 1.0E-6;

   --  The point of the linear program, with whole numbers where they must be:
   --  the nearest ones or, for Safely, larger ones where no row minds and
   --  smaller ones elsewhere
   procedure Round_Point
     (Model : Mixed_Problem; Work : in out Workspace; Safely : Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, Work)
   is
      X, Nearest : Long_Float;
   begin
      for J in 1 .. Model.Num_Vars loop
         X := Work.Answer.X (J);
         if Model.Is_Integer (J) then
            Nearest := Long_Float'Rounding (X);
            X := Within_Node
              (Work, J,
               (if not Safely or else abs (X - Nearest) <= Noise then Nearest
                elsif Work.Can_Rise (J) then Long_Float'Ceiling (X)
                else Long_Float'Floor (X)));
         end if;
         Work.Point (J) := X;
      end loop;
   end Round_Point;

   --  Keeps Work.Point if it is feasible and better than the best so far.
   procedure Offer_Point
     (Model  : Mixed_Problem;
      Work   : Workspace;
      Result : in out Mixed_Solution;
      State  : in out Search;
      Slack  : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work)
       and then Result.Num_Vars = Model.Num_Vars
       and then not State.Is_Unbounded
       and then Is_Kept (Model, Result, State, Slack),
     Post   => Is_Kept (Model, Result, State, Slack)
       and then State.Open = State.Open'Old
       and then Result.Nodes = Result.Nodes'Old
   is
      Value : constant Finite_Float :=
        Certificates.Objective_Of (Model.Linear, Work.Point);
   begin
      if (State.Has_Point
          and then Signed (Model.Linear.Sense, Value) >= State.Best)
        or else not Is_Feasible_Point (Model, Work.Point, Value, Slack)
      then
         return;
      end if;
      Result.X := Work.Point;
      Result.Objective := Value;
      State.Has_Point := True;
      State.Best := Signed (Model.Linear.Sense, Value);
      State.Is_Unbounded := State.Has_Ray
        and then Certificates.Verify_Unbounded
                   (Model.Linear, Result.X, Result.Ray, Slack);
   end Offer_Point;

   ---------------
   -- Branching --
   ---------------

   --  The variable that is furthest from a whole number, or 0 if there is
   --  only one value left for each. The node becomes two, with the values up
   --  to Split and from Split + 1.
   procedure Choose_Branch
     (Model : Mixed_Problem;
      Work  : Workspace;
      J     : out Dimension;
      Split : out Finite_Float)
   with
     Global => null,
     Pre    => Same_Size (Model, Work),
     Post   => J <= Model.Num_Vars
       and then
       (if J > 0
        then Split >= Work.Node.Lower (J)
          and then Split + 1.0 <= Work.Node.Upper (J))
   is
      Is_Solved : constant Boolean := Work.Answer.Status = Optimal_Verified;
      Low, High : Bound_Float;
      X, Cut    : Finite_Float;
      Distance  : Long_Float;
      Furthest  : Long_Float := -1.0;
   begin
      J := 0;
      Split := 0.0;
      for K in 1 .. Model.Num_Vars loop
         Low := Work.Node.Lower (K);
         High := Work.Node.Upper (K);
         if Model.Is_Integer (K)
           and then Low >= -Max_Integer and then High <= Max_Integer
         then
            X := (if Is_Solved then Within_Node (Work, K, Work.Answer.X (K))
                  else 0.5 * (Low + High));
            Cut := Long_Float'Max
              (Low, Long_Float'Min (High - 1.0, Long_Float'Floor (X)));
            Distance := abs (X - Long_Float'Rounding (X));
            if Distance > Furthest and then Cut + 1.0 <= High then
               J := K;
               Furthest := Distance;
               Split := Cut;
            end if;
         end if;
         pragma Loop_Invariant (J <= K);
         pragma Loop_Invariant
           (if J > 0
            then Split >= Work.Node.Lower (J)
              and then Split + 1.0 <= Work.Node.Upper (J));
      end loop;
   end Choose_Branch;

   --  Replaces the node at hand by two smaller ones, if there is a variable
   --  to split it by and room for them. The one with the smaller values comes
   --  next.
   procedure Branch
     (Model : Mixed_Problem;
      Work  : in out Workspace;
      State : in out Search;
      Bound : Finite_Float)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then State.Open < Work.Max_Nodes,
     Post   => State.Open <= Work.Max_Nodes
       and then State.Has_Point = State.Has_Point'Old
       and then State.Has_Ray = State.Has_Ray'Old
       and then State.Is_Unbounded = State.Is_Unbounded'Old
   is
      J     : Dimension;
      Split : Finite_Float;
   begin
      Choose_Branch (Model, Work, J, Split);
      if J = 0 or else State.Open + 2 > Work.Max_Nodes then
         State.Least := Long_Float'Min (State.Least, Bound);
         State.Is_Undecided := True;
         return;
      end if;
      Put_Node
        (Work, State.Open + 1, J, Split + 1.0, Work.Node.Upper (J), Bound);
      Put_Node (Work, State.Open + 2, J, Work.Node.Lower (J), Split, Bound);
      State.Open := State.Open + 2;
   end Branch;

   -----------
   -- Solve --
   -----------

   --  Uses the answer to the linear program of the node at hand, for which
   --  Floor was known to be a bound.
   procedure Examine
     (Model  : Mixed_Problem;
      Work   : in out Workspace;
      Result : in out Mixed_Solution;
      State  : in out Search;
      Floor  : Finite_Float;
      Slack  : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work)
       and then Result.Num_Vars = Model.Num_Vars
       and then State.Open < Work.Max_Nodes
       and then not State.Is_Unbounded
       and then Is_Kept (Model, Result, State, Slack),
     Post   => State.Open <= Work.Max_Nodes
       and then Result.Nodes = Result.Nodes'Old
       and then Is_Kept (Model, Result, State, Slack)
   is
      Bound : Finite_Float := Floor;
   begin
      case Work.Answer.Status is
         when Infeasible_Verified =>
            null;

         when Optimal_Verified =>
            if not State.Has_Ray then
               Bound := Signed (Model.Linear.Sense, Work.Answer.Dual_Bound);
               if State.Is_Whole then
                  Bound := Long_Float'Ceiling (Bound);
               end if;
            end if;
            for Safely in Boolean loop
               Round_Point (Model, Work, Safely);
               Offer_Point (Model, Work, Result, State, Slack);
               if State.Is_Unbounded then
                  return;
               end if;
               pragma Loop_Invariant (State.Open = State.Open'Loop_Entry);
               pragma Loop_Invariant (Result.Nodes = Result.Nodes'Loop_Entry);
               pragma Loop_Invariant (not State.Is_Unbounded);
               pragma Loop_Invariant (Is_Kept (Model, Result, State, Slack));
            end loop;
            Branch (Model, Work, State, Bound);

         when Unbounded_Verified =>
            --  The ray leaves variables with two bounds alone, and thus the
            --  whole numbers: it improves any feasible point. To find one,
            --  this node is the next one again, now without a cost.
            State.Has_Ray := True;
            State.Least := Finite_Float'First;
            Result.Ray := Work.Answer.Ray;
            State.Is_Unbounded := State.Has_Point
              and then Certificates.Verify_Unbounded
                         (Model.Linear, Result.X, Result.Ray, Slack);
            State.Open := State.Open + 1;
            Work.Node.Cost := [others => 0.0];

         when Iteration_Limit =>
            State.Least := Long_Float'Min (State.Least, Floor);
            State.Is_Stopped := True;

         when Numerical_Difficulties | Invalid_Model | Feasible_Suboptimal
            | Nonconvex_Objective =>
            Branch (Model, Work, State, Bound);
      end case;
   end Examine;

   --  What the search has shown
   procedure Conclude
     (Model  : Mixed_Problem;
      Work   : Workspace;
      Result : in out Mixed_Solution;
      State  : Search;
      Slack  : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work)
       and then Result.Num_Vars = Model.Num_Vars
       and then State.Open <= Work.Max_Nodes
       and then Is_Kept (Model, Result, State, Slack),
     Post   => Result.Nodes = Result.Nodes'Old
       and then Is_Proved (Model, Result, Slack)
   is
      Least : Finite_Float := State.Least;
   begin
      if State.Is_Unbounded then
         Result.Status := Unbounded_Verified;
         Result.Objective := 0.0;
         return;
      end if;
      Result.Ray := [others => 0.0];
      if State.Has_Point then
         for K in 1 .. State.Open loop
            Least := Long_Float'Min (Least, Work.Floor (K));
         end loop;
         Result.Dual_Bound := Signed
           (Model.Linear.Sense, Long_Float'Min (Least, State.Best));
         Result.Status := Feasible_Suboptimal;
         if Certificates.Verify_Gap
              (Model.Linear.Sense, Result.Objective, Result.Dual_Bound,
               Slack.Gap)
         then
            Result.Status := Optimal_Verified;
         end if;
      elsif State.Open > 0 or else State.Is_Stopped then
         Result.Status := Iteration_Limit;
      elsif State.Is_Undecided then
         Result.Status := Numerical_Difficulties;
      else
         Result.Status := Infeasible_Verified;
      end if;
   end Conclude;

   procedure Solve
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural := 100_000;
      Max_Iterations : Natural := 10_000;
      Slack          : Tolerances := Default_Tolerances)
   is
      State    : Search;
      Is_Empty : Boolean;
      Floor    : Finite_Float;
   begin
      Clear (Result);
      if not Is_Valid (Model) then
         return;
      end if;
      Load (Model, Work, Is_Empty);
      if Is_Empty then
         Result.Status := Infeasible_Verified;
         return;
      end if;
      State.Is_Whole := Has_Whole_Cost (Model);
      Put_Node
        (Work, 1, 1, Work.Node.Lower (1), Work.Node.Upper (1),
         Finite_Float'First);
      State.Open := 1;

      while State.Open > 0 and then Result.Nodes < Max_Solves
        and then not State.Is_Unbounded
      loop
         pragma Loop_Invariant (State.Open <= Work.Max_Nodes);
         pragma Loop_Invariant (Result.Nodes < Max_Solves);
         pragma Loop_Invariant (Is_Kept (Model, Result, State, Slack));
         pragma Loop_Variant
           (Increases => Result.Nodes, Decreases => State.Open);
         Take_Node (Work, State.Open);
         Floor := Work.Floor (State.Open);
         State.Open := State.Open - 1;
         if State.Has_Point and then Is_Near (State.Best, Floor, Slack.Gap)
         then
            State.Least := Long_Float'Min (State.Least, Floor);
         else
            --  The memory may still hold the tableau of another problem.
            if Result.Nodes = 0 then
               LP.Solve
                 (Work.Node, Work.Simplex, Work.Answer, Max_Iterations,
                  Slack);
            else
               LP.Solve_Again
                 (Work.Node, Work.Simplex, Work.Answer, Max_Iterations,
                  Slack);
            end if;
            Result.Nodes := Result.Nodes + 1;
            Result.Iterations := Result.Iterations
              + Natural'Min
                  (Work.Answer.Iterations, Natural'Last - Result.Iterations);
            Examine (Model, Work, Result, State, Floor, Slack);
         end if;
      end loop;
      Conclude (Model, Work, Result, State, Slack);
   end Solve;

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
      Model.Is_Integer := [others => True];
      Model.Linear.Sense := Maximize;
      Model.Linear.Cost := Value;
      Model.Linear.Lower := [others => 0.0];
      Model.Linear.Upper := [others => 0.0];
      Model.Linear.A := [others => [others => 0.0]];
      Model.Linear.Row_Min := [others => -Infinity_Bound];
      Model.Linear.Row_Max := [others => Capacity];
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

   --  The columns of Lot, which follow those of the lots before it
   procedure Set_Choices
     (Cost, Load : Matrix;
      Lot        : Index;
      C          : in out Coeff_Vector;
      A          : in out Matrix)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Load'First (1) = 1 and then Load'First (2) = 1
       and then Load'Last (1) = Cost'Last (1)
       and then Load'Last (2) = Cost'Last (2)
       and then Cost'Last (1) in Index and then Cost'Last (2) in Index
       and then Cost'Last (1) <= Max_Dimension / Cost'Last (2)
       and then C'First = 1 and then A'First (1) = 1 and then A'First (2) = 1
       and then C'Last = Cost'Last (1) * Cost'Last (2)
       and then A'Last (2) = C'Last
       and then A'Last (1) = Cost'Last (1) + Cost'Last (2)
       and then Lot <= Cost'Last (1),
     Post   =>
       (for all J in 1 .. (Lot - 1) * Cost'Last (2) => C (J) = C'Old (J))
       and then
       (for all I in A'Range (1) =>
          (for all J in 1 .. (Lot - 1) * Cost'Last (2) =>
             A (I, J) = A'Old (I, J)))
       and then
       (for all Line in Cost'Range (2) =>
          Is_Choice
            (Cost, Load, C, A, Lot, Line, Choice (Cost'Last (2), Lot, Line)))
   is
      Lines : constant Index := Cost'Last (2);
      Start : constant Dimension := (Lot - 1) * Lines;
   begin
      pragma Assert (Start + Lines <= C'Last);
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
            pragma Loop_Invariant
              (for all K in A'Range (1) =>
                 (for all J in 1 .. Start + Line - 1 =>
                    A (K, J) = A'Loop_Entry (K, J)));
         end loop;
         pragma Loop_Invariant
           (for all J in 1 .. Start => C (J) = C'Loop_Entry (J));
         pragma Loop_Invariant
           (for all K in A'Range (1) =>
              (for all J in 1 .. Start => A (K, J) = A'Loop_Entry (K, J)));
         pragma Loop_Invariant
           (for all L in 1 .. Line =>
              Is_Choice (Cost, Load, C, A, Lot, L, Start + L));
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
      Model.Is_Integer := [others => True];
      Model.Linear.Sense := Minimize;
      Model.Linear.Cost := [others => 0.0];
      Model.Linear.Lower := [others => 0.0];
      Model.Linear.Upper := [others => 1.0];
      Model.Linear.A := [others => [others => 0.0]];
      Model.Linear.Row_Min := [others => -Infinity_Bound];
      Model.Linear.Row_Max := [others => 1.0];
      for Lot in 1 .. Lots loop
         Model.Linear.Row_Min (Lot) := 1.0;
         pragma Loop_Invariant
           (for all K in 1 .. Lot => Model.Linear.Row_Min (K) = 1.0);
         pragma Loop_Invariant
           (for all I in Lot + 1 .. Model.Num_Rows =>
              not Has_Lower (Model.Linear.Row_Min (I)));
      end loop;
      for Line in 1 .. Lines loop
         Model.Linear.Row_Max (Lots + Line) := Capacity (Line);
         pragma Loop_Invariant
           (for all Lot in 1 .. Lots => Model.Linear.Row_Max (Lot) = 1.0);
         pragma Loop_Invariant
           (for all L in 1 .. Line =>
              Model.Linear.Row_Max (Lots + L) = Capacity (L));
      end loop;
      for Lot in 1 .. Lots loop
         Set_Choices (Cost, Load, Lot, Model.Linear.Cost, Model.Linear.A);
         pragma Assert
           (for all K in 1 .. Lot - 1 =>
              (for all Line in 1 .. Lines =>
                 Choice (Lines, K, Line) <= (Lot - 1) * Lines
                 and then
                 Is_Choice
                   (Cost, Load, Model.Linear.Cost, Model.Linear.A, K, Line,
                    Choice (Lines, K, Line))));
         pragma Loop_Invariant
           (for all K in 1 .. Lot =>
              (for all Line in 1 .. Lines =>
                 Choice (Lines, K, Line) <= Lot * Lines
                 and then
                 Is_Choice
                   (Cost, Load, Model.Linear.Cost, Model.Linear.A, K, Line,
                    Choice (Lines, K, Line))));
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
       and then From <= Pieces'Last + 1
       and then Room in 0 .. 2 * 10 ** 9 and then Rest in 0 .. Room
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
      Row    : constant Index := Patterns'Last (1);
      Before : constant Pattern_Table := Patterns with Ghost;
      Fits   : Int64;
   begin
      for P in From .. Pieces'Last loop
         pragma Loop_Invariant (Rest in 0 .. Room);
         pragma Loop_Invariant
           (Used_Length (Patterns, Pieces, Kerf, Row, P - 1) + Big (Rest)
              = Big (Room));
         pragma Loop_Invariant (Same_Rows (Before, Patterns, Row - 1));
         Fits := Int64'Min
           (Int64 (Count'Last), Rest / Size (Pieces, Kerf, P));
         pragma Assert (Fits * Size (Pieces, Kerf, P) in 0 .. Rest);
         pragma Assert
           (Big (Fits * Size (Pieces, Kerf, P))
              = Big (Fits) * Big (Size (Pieces, Kerf, P)));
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
         pragma Loop_Invariant
           (for all K in Patterns'Range (1) =>
              (if K /= Last + 1
               then (for all Q in Pieces'Range =>
                       Patterns (K, Q) = Before (K, Q))));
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
       and then Room in 0 .. 2 * 10 ** 9 and then Rest in 0 .. Room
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
      pragma Assert
        (Big (Taken)
           = Big (Int64 (Patterns (Row, Next)))
               * Big (Size (Pieces, Kerf, Next)));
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
            pragma Assert
              (Int64 (Uses) * Int64 (Patterns (K, P)) >= Int64 (Demand (P)));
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
      Model.Is_Integer := [others => True];
      Model.Linear.Sense := Minimize;
      Model.Linear.Cost := [others => 1.0];
      Model.Linear.Lower := [others => 0.0];
      Model.Linear.Upper := [others => 0.0];
      Model.Linear.A := [others => [others => 0.0]];
      Model.Linear.Row_Min := [others => 0.0];
      Model.Linear.Row_Max := [others => Infinity_Bound];
      for P in Demand'Range loop
         Model.Linear.Row_Min (P) := Long_Float (Demand (P));
         for K in 1 .. Model.Num_Vars loop
            Model.Linear.A (P, K) := Long_Float (Patterns (K, P));
            pragma Loop_Invariant
              (for all L in 1 .. K =>
                 Model.Linear.A (P, L) = Long_Float (Patterns (L, P)));
            pragma Loop_Invariant
              (for all Q in 1 .. P - 1 =>
                 (for all L in 1 .. Model.Num_Vars =>
                    Model.Linear.A (Q, L) = Long_Float (Patterns (L, Q))));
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
