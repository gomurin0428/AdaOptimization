pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Certificates;
with Optimization.LP;
with Optimization.Spec.Flow;
with Optimization.Spec.Mixed;
with Optimization.Types;

--  Linear programs in which some variables take whole numbers only: branch
--  and bound over a pool of open nodes of a fixed size.
--
--  There is no recursion: a node is the box of values it stands for, the pool
--  is part of the workspace, and the stack use does not depend on the size of
--  the problem or of the search. Each node's linear program is solved from the
--  basis of the one before, and is only ever left out on the word of a
--  certificate: a proved bound that is not better than the best point found,
--  or a proof that the node is empty. If every variable has two bounds, it is
--  also proved that the nodes together are the whole problem, so that the
--  answer holds for all points (Holds_For_All). For other problems, that is
--  tested.
package Optimization.MIP
  with SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build
   pragma Assertion_Policy (Contract_Cases => Ignore);  --  in every build

   use Optimization.Types;
   use Optimization.Spec.Flow;
   use type Integer_Value;

   --  Max_Nodes is how many nodes can be open at the same time. The search
   --  goes to the bottom first, so that one more than the sum of Upper - Lower
   --  over the integer variables is always enough: for variables that are 0
   --  or 1, one more than there are of them.
   type Workspace
     (Num_Vars : Index; Num_Rows : Dimension; Max_Nodes : Index) is private;

   --  Status:
   --    Optimal_Verified: X is feasible, its whole numbers are exact, and its
   --      value is within Tolerance.Gap of Dual_Bound
   --    Feasible_Suboptimal: the same, but with a larger gap, since nodes
   --      were left undecided: at one of the limits, because the pool was
   --      full, or because of rounding errors
   --    Infeasible_Verified: every node was proved to be empty
   --    Unbounded_Verified: X is feasible, and Ray improves it without end
   --    Iteration_Limit: no feasible point yet, but nodes that were left
   --      undecided at one of the limits or because the pool was full
   --    Numerical_Difficulties: no feasible point, but nodes that rounding
   --      errors left undecided
   --    Invalid_Model: not Is_Valid (Model)
   --  The limits: a call solves the linear programs of at most Max_Solves
   --  nodes, with at most Max_Iterations pivots for all of them together.
   procedure Solve
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural := 100_000;
      Max_Iterations : Natural := Natural'Last;
      Tolerance      : Tolerances := Default_Tolerances)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars,
     Post   => Result.Nodes <= Max_Solves
       and then Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then
         (if Is_Stopped (Work)
          then Result.Status in Feasible_Suboptimal | Iteration_Limit),
     Contract_Cases =>
       (Spec.Has_All_Bounds (Model.Linear) =>
          Spec.Mixed.Holds_For_All (Model, Result)
          and then Is_Search_Of (Model, Work),
        others => True);

   --  One of the limits ended the last call with Work before the search was
   --  complete, and Continue goes on from there.
   function Is_Stopped (Work : Workspace) return Boolean
   with Global => null;

   --  Goes on with the search where the last call with Work stopped, even if
   --  that was in the middle of a node. So the caller can look at a clock
   --  between two parts of it, or at a flag that says to stop:
   --
   --    Solve (Model, Work, Result, Max_Iterations => 1000);
   --    while Is_Stopped (Work) and then Clock < Deadline loop
   --       Continue (Model, Work, Result, Max_Iterations => 1000);
   --    end loop;
   --
   --  After every part, Result has the best point so far and the bound that is
   --  proved so far. Its Nodes and Iterations are those of this call alone.
   --  Model and Tolerance must be those of the call that stopped. If they are
   --  not, or if no call stopped, this is the same as Solve.
   procedure Continue
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural := 100_000;
      Max_Iterations : Natural := Natural'Last;
      Tolerance      : Tolerances := Default_Tolerances)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars,
     Post   => Result.Nodes <= Max_Solves
       and then Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then
         (if Is_Stopped (Work)
          then Result.Status in Feasible_Suboptimal | Iteration_Limit),
     Contract_Cases =>
       (Spec.Has_All_Bounds (Model.Linear)
          and then Is_Search_Of (Model, Work) =>
          Spec.Mixed.Holds_For_All (Model, Result)
          and then Is_Search_Of (Model, Work),
        others => True);

   --  What Work keeps of a search that stopped is right for Model: each
   --  solution is in an open node, or a bound is known for it. This is what
   --  Continue needs to speak for all points; Solve and Continue leave it
   --  behind, and only the proof uses it.
   function Is_Search_Of
     (Model : Mixed_Problem; Work : Workspace) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows;

   --  X has whole numbers where it must, satisfies the constraints within
   --  Tolerance.Primal, and has this objective value. A row whose variables
   --  all are whole numbers allows no more when its bounds are large: what is
   --  little for them could still be several whole units. If its coefficients
   --  and bounds are whole numbers, too, such a row holds exactly, as long as
   --  its products and its bound add up to less than 0.9 / Tolerance.Rounding
   --  (Spec.Mixed.Lemmas.Theorem_Whole_Row).
   function Is_Feasible_Point
     (Model     : Mixed_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Tolerance : Tolerances) return Boolean
   is
     (Has_Whole_Numbers (Model, X)
      and then
      (for all I in 1 .. Model.Num_Rows =>
         (if Is_Whole_Row (Model, I)
          then Certificates.Verify_Row (Model.Linear, X, I, Tolerance)))
      and then Certificates.Verify_Feasible (Model.Linear, X, Tolerance.Primal)
      and then
        Certificates.Verify_Objective
          (Model.Linear, X, Objective, Tolerance.Gap))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars;

   --  What the status of an answer claims about its point has passed the
   --  checks. The bound itself is the least of the bounds that certificates
   --  proved for the nodes.
   function Is_Proved
     (Model     : Mixed_Problem;
      Result    : Mixed_Solution;
      Tolerance : Tolerances) return Boolean
   is
     (case Result.Status is
        when Optimal_Verified    =>
          Is_Feasible_Point (Model, Result.X, Result.Objective, Tolerance)
          and then
          Certificates.Verify_Gap
            (Model.Linear.Sense, Result.Objective, Result.Dual_Bound,
             Tolerance.Gap),
        when Feasible_Suboptimal =>
          Is_Feasible_Point (Model, Result.X, Result.Objective, Tolerance),
        when Unbounded_Verified  =>
          Has_Whole_Numbers (Model, Result.X)
          and then
          Certificates.Verify_Unbounded
            (Model.Linear, Result.X, Result.Ray, Tolerance),
        when Invalid_Model       => not Is_Valid (Model),
        when Infeasible_Verified | Iteration_Limit
           | Numerical_Difficulties => True,
        when Nonconvex_Objective => False)
   with
     Global => null,
     Pre    => Result.Num_Vars = Model.Num_Vars;

   --------------
   -- Knapsack --
   --------------

   --  Which items to take for the most value within Capacity: variable J is
   --  how many of item J, from 0 to Copies (J).
   procedure Set_Knapsack
     (Value, Weight : Coeff_Vector;
      Copies        : Match_Vector;
      Capacity      : Coeff_Float;
      Model         : out Mixed_Problem)
   with
     Global => null,
     Pre    => Model.Num_Rows = 1
       and then Value'First = 1 and then Value'Last = Model.Num_Vars
       and then Weight'First = 1 and then Weight'Last = Model.Num_Vars
       and then Copies'First = 1 and then Copies'Last = Model.Num_Vars,
     Post   => Model.Linear.Sense = Maximize
       and then not Has_Lower (Model.Linear.Row_Min (1))
       and then Model.Linear.Row_Max (1) = Capacity
       and then
       (for all J in 1 .. Model.Num_Vars =>
          Model.Is_Integer (J)
          and then Model.Linear.Cost (J) = Value (J)
          and then Model.Linear.A (1, J) = Weight (J)
          and then Model.Linear.Lower (J) = 0.0
          and then Model.Linear.Upper (J) = Long_Float (Copies (J)));

   --------------------
   -- Lot assignment --
   --------------------

   --  Each lot goes to one line; a line takes lots up to its capacity.
   --  Variable Choice (Num_Lines, Lot, Line) is 1 if Lot goes to Line.

   function Choice (Num_Lines, Lot, Line : Index) return Positive is
     ((Lot - 1) * Num_Lines + Line)
   with
     Global => null,
     Pre    => Line <= Num_Lines and then Lot <= Max_Dimension / Num_Lines;

   --  Column J of A, and its cost in C, are those of sending Lot to Line: it
   --  counts once in the row of the lot, which are the first ones, and with
   --  its load in the row of the line.
   function Is_Choice
     (Cost, Load : Matrix;
      C          : Coeff_Vector;
      A          : Matrix;
      Lot, Line  : Index;
      J          : Index) return Boolean
   is
     (C (J) = Cost (Lot, Line)
      and then
      (for all I in A'Range (1) =>
         A (I, J) = (if I = Lot then 1.0
                     elsif I = Cost'Last (1) + Line then Load (Lot, Line)
                     else 0.0)))
   with
     Ghost,
     Global => null,
     Pre    => Lot in Cost'Range (1) and then Line in Cost'Range (2)
       and then Lot in Load'Range (1) and then Line in Load'Range (2)
       and then Cost'Last (1) in Index
       and then J in C'Range and then J in A'Range (2);

   procedure Set_Lot_Assignment
     (Cost, Load : Matrix;
      Capacity   : Coeff_Vector;
      Model      : out Mixed_Problem)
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
       and then Model.Num_Rows = Cost'Last (1) + Cost'Last (2),
     Post   => Model.Linear.Sense = Minimize
       and then
       (for all J in 1 .. Model.Num_Vars =>
          Model.Is_Integer (J)
          and then Model.Linear.Lower (J) = 0.0
          and then Model.Linear.Upper (J) = 1.0)
       and then
       (for all Lot in Cost'Range (1) =>
          Model.Linear.Row_Min (Lot) = 1.0
          and then Model.Linear.Row_Max (Lot) = 1.0)
       and then
       (for all Line in Cost'Range (2) =>
          not Has_Lower (Model.Linear.Row_Min (Cost'Last (1) + Line))
          and then
            Model.Linear.Row_Max (Cost'Last (1) + Line) = Capacity (Line))
       and then
       (for all Lot in Cost'Range (1) =>
          (for all Line in Cost'Range (2) =>
             Is_Choice
               (Cost, Load, Model.Linear.Cost, Model.Linear.A, Lot, Line,
                Choice (Cost'Last (2), Lot, Line))));

   -------------------
   -- Cutting stock --
   -------------------

   --  Pieces of several lengths are cut from stock of one length. A pattern
   --  says how many of each piece to cut from one stock length; the model
   --  finds how often to use each pattern so that there are enough of every
   --  piece, with the least stock. Lengths are whole numbers, in any unit.

   subtype Length is Positive range 1 .. 10 ** 9;
   subtype Kerf_Width is Natural range 0 .. 10 ** 9;
   subtype Count is Natural range 0 .. 10 ** 6;
   type Length_Vector is array (Positive range <>) of Length;
   type Count_Vector is array (Positive range <>) of Count;
   type Pattern_Table is
     array (Positive range <>, Positive range <>) of Count;

   --  Patterns (K, P) is the number of pieces P in pattern K, for K up to
   --  Last: all patterns that leave no room for another piece, or Is_All is
   --  False. That happens if there are more of them than Patterns has rows
   --  but one (the last row is for the search), if the search took more than
   --  Max_Steps, or if a stock length has room for more pieces than a Count
   --  can be. Each cut turns Kerf of the length into chips.
   procedure Make_Patterns
     (Stock     : Length;
      Pieces    : Length_Vector;
      Kerf      : Kerf_Width;
      Patterns  : out Pattern_Table;
      Last      : out Dimension;
      Is_All    : out Boolean;
      Max_Steps : Natural := 1_000_000)
   with
     Global => null,
     Pre    => Pieces'First = 1 and then Pieces'Last in Index
       and then Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Patterns'Last (1) in Index
       and then Patterns'Last (2) = Pieces'Last,
     Post   => Last < Patterns'Last (1)
       and then
       (for all K in 1 .. Last =>
          Used_Length (Patterns, Pieces, Kerf, K, Pieces'Last)
            <= Big (Int64 (Stock) + Int64 (Kerf)));

   --  What pieces 1 .. Last of pattern K take, each with a cut. The last cut
   --  can fall behind the end of the stock.
   function Used_Length
     (Patterns : Pattern_Table;
      Pieces   : Length_Vector;
      Kerf     : Kerf_Width;
      K        : Positive;
      Last     : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Used_Length (Patterns, Pieces, Kerf, K, Last - 1)
             + Big (Int64 (Patterns (K, Last)))
                 * Big (Int64 (Pieces (Last)) + Int64 (Kerf)))
   with
     Ghost,
     Global => null,
     Pre    => Pieces'First = 1 and then Patterns'First (2) = 1
       and then K in Patterns'Range (1)
       and then Last <= Pieces'Last and then Last <= Patterns'Last (2),
     Post   => Used_Length'Result >= 0,
     Subprogram_Variant => (Decreases => Last);

   --  How often pattern K can be of use: then there are enough of each of its
   --  pieces.
   function Most_Uses
     (Patterns : Pattern_Table; Demand : Count_Vector; K : Positive)
      return Count
   with
     Global => null,
     Pre    => Patterns'First (2) = 1 and then Demand'First = 1
       and then Patterns'Last (2) = Demand'Last
       and then K in Patterns'Range (1),
     Post   =>
       (for all P in Demand'Range =>
          (if Patterns (K, P) > 0
           then Int64 (Most_Uses'Result) * Int64 (Patterns (K, P))
                  >= Int64 (Demand (P))));

   --  The least number of stock lengths that give Demand (P) of each piece P
   --  or more: variable K is how often to use pattern K.
   procedure Set_Cutting_Stock
     (Patterns : Pattern_Table;
      Demand   : Count_Vector;
      Model    : out Mixed_Problem)
   with
     Global => null,
     Pre    => Patterns'First (1) = 1 and then Patterns'First (2) = 1
       and then Demand'First = 1
       and then Patterns'Last (1) >= Model.Num_Vars
       and then Patterns'Last (2) = Demand'Last
       and then Model.Num_Rows = Demand'Last,
     Post   => Model.Linear.Sense = Minimize
       and then
       (for all P in Demand'Range =>
          Model.Linear.Row_Min (P) = Long_Float (Demand (P))
          and then not Has_Upper (Model.Linear.Row_Max (P)))
       and then
       (for all K in 1 .. Model.Num_Vars =>
          Model.Is_Integer (K)
          and then Model.Linear.Cost (K) = 1.0
          and then Model.Linear.Lower (K) = 0.0
          and then Model.Linear.Upper (K)
                     = Long_Float (Most_Uses (Patterns, Demand, K)))
       and then
       (for all P in Demand'Range =>
          (for all K in 1 .. Model.Num_Vars =>
             Model.Linear.A (P, K) = Long_Float (Patterns (K, P))));

private

   type Bound_Table is
     array (Positive range <>, Positive range <>) of Bound_Float;

   --  The open nodes: their boxes, and what is known to bound their objective
   --  values from below (as a minimization)
   type Node_Pool (Num_Vars, Max_Nodes : Index) is record
      Low, High : Bound_Table (1 .. Max_Nodes, 1 .. Num_Vars) :=
        [others => [others => 0.0]];
      Floor     : Vector (1 .. Max_Nodes) := [others => 0.0];
   end record;

   --  Where a search is. Inside of it, objective values have the signs of a
   --  minimization.
   type Search is record
      --  Nodes 1 .. Open of the pool still have to be looked at.
      Open : Dimension := 0;

      --  Result.X is a feasible point, and Best its objective value.
      Has_Point : Boolean := False;
      Best      : Finite_Float := Finite_Float'Last;

      --  No point of the nodes that were closed has a smaller value.
      Least : Finite_Float := Finite_Float'Last;

      --  Some nodes were closed without knowing what is in them: because the
      --  pool was full, or because of rounding errors.
      Was_Full     : Boolean := False;
      Is_Undecided : Boolean := False;

      --  The value of every point is a whole number.
      Is_Whole : Boolean := False;

      --  Result.Ray improves every point without end; the search is only for
      --  a feasible one. Is_Unbounded: it was found.
      Has_Ray      : Boolean := False;
      Is_Unbounded : Boolean := False;
   end record;

   type Workspace
     (Num_Vars : Index; Num_Rows : Dimension; Max_Nodes : Index) is
   record
      --  The problem with the bounds of the node at hand
      Node    : Dense_Problem (Num_Vars, Num_Rows);
      Simplex : LP.Workspace (Num_Vars, Num_Rows);
      Answer  : Solution (Num_Vars, Num_Rows);

      --  Simplex has a basis of this problem. Is_Halfway: the linear program
      --  of the last open node stopped at the limit, after Pivots of them, and
      --  goes on from there.
      Has_Basis  : Boolean := False;
      Is_Halfway : Boolean := False;
      Pivots     : Natural := 0;

      Pool    : Node_Pool (Num_Vars, Max_Nodes);

      --  A point to try, and the variables that can be larger without a row
      --  that minds
      Point    : Vector (1 .. Num_Vars) := [others => 0.0];
      Can_Rise : Flag_Vector (1 .. Num_Vars) := [others => False];

      --  What Continue needs if a limit ended the last call: where the search
      --  was, its best point and ray, and what it is about, as far as Node
      --  does not say that
      Is_Stopped   : Boolean := False;
      State        : Search;
      Best         : Mixed_Solution (Num_Vars);
      Is_Integer   : Flag_Vector (1 .. Num_Vars) := [others => False];
      Cost         : Coeff_Vector (1 .. Num_Vars) := [others => 0.0];
      Lower, Upper : Bound_Vector (1 .. Num_Vars) := [others => 0.0];
      Tolerance    : Tolerances := Default_Tolerances;
   end record;

   function Is_Stopped (Work : Workspace) return Boolean is
     (Work.Is_Stopped);

end Optimization.MIP;
