pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Certificates;
with Optimization.LP;
with Optimization.Spec.Flow;
with Optimization.Types;

--  Linear programs in which some variables take whole numbers only: branch
--  and bound over a pool of open nodes of a fixed size.
--
--  There is no recursion: a node is the box of values it stands for, the pool
--  is part of the workspace, and the stack use does not depend on the size of
--  the problem or of the search. Each node's linear program is solved from the
--  basis of the one before, and is only ever left out on the word of a
--  certificate: a proved bound that is not better than the best point found,
--  or a proof that the node is empty.
package Optimization.MIP
  with SPARK_Mode
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   use Optimization.Types;
   use Optimization.Spec.Flow;
   use type Integer_Value;

   --  Max_Nodes is how many nodes can be open at the same time. The search
   --  goes to the bottom first, so that one more than the number of integer
   --  variables is enough if those are 0 or 1.
   type Workspace
     (Num_Vars : Index; Num_Rows : Dimension; Max_Nodes : Index) is private;

   --  Status:
   --    Optimal_Verified: X is feasible, its whole numbers are exact, and its
   --      value is within Slack.Gap of Dual_Bound
   --    Feasible_Suboptimal: the same, but the search ended early (after
   --      Max_Solves nodes, or since the pool was full) with a larger gap
   --    Infeasible_Verified: every node was proved to be empty
   --    Unbounded_Verified: X is feasible, and Ray improves it without end
   --    Iteration_Limit: Max_Solves nodes, and no feasible point yet
   --    Numerical_Difficulties: no feasible point, but nodes that rounding
   --      errors or the size of the pool left undecided
   --    Invalid_Model: not Is_Valid (Model)
   --  Max_Iterations limits the pivots for each node.
   procedure Solve
     (Model          : Mixed_Problem;
      Work           : in out Workspace;
      Result         : out Mixed_Solution;
      Max_Solves     : Natural := 100_000;
      Max_Iterations : Natural := 10_000;
      Slack          : Tolerances := Default_Tolerances)
   with
     Global => null,
     Pre    => Work.Num_Vars = Model.Num_Vars
       and then Work.Num_Rows = Model.Num_Rows
       and then Result.Num_Vars = Model.Num_Vars,
     Post   => Result.Nodes <= Max_Solves
       and then Is_Proved (Model, Result, Slack);

   --  X has whole numbers where it must, satisfies the constraints within
   --  Slack.Primal, and has this objective value.
   function Is_Feasible_Point
     (Model     : Mixed_Problem;
      X         : Vector;
      Objective : Finite_Float;
      Slack     : Tolerances) return Boolean
   is
     (Has_Whole_Numbers (Model, X)
      and then Certificates.Verify_Feasible (Model.Linear, X, Slack.Primal)
      and then
        Certificates.Verify_Objective (Model.Linear, X, Objective, Slack.Gap))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars;

   --  What the status of an answer claims about its point has passed the
   --  checks. The bound itself is the least of the bounds that certificates
   --  proved for the nodes.
   function Is_Proved
     (Model  : Mixed_Problem;
      Result : Mixed_Solution;
      Slack  : Tolerances) return Boolean
   is
     (case Result.Status is
        when Optimal_Verified    =>
          Is_Feasible_Point (Model, Result.X, Result.Objective, Slack)
          and then
          Certificates.Verify_Gap
            (Model.Linear.Sense, Result.Objective, Result.Dual_Bound,
             Slack.Gap),
        when Feasible_Suboptimal =>
          Is_Feasible_Point (Model, Result.X, Result.Objective, Slack),
        when Unbounded_Verified  =>
          Has_Whole_Numbers (Model, Result.X)
          and then
          Certificates.Verify_Unbounded
            (Model.Linear, Result.X, Result.Ray, Slack),
        when Invalid_Model       => not Is_Valid (Model),
        when Infeasible_Verified | Iteration_Limit
           | Numerical_Difficulties => True,
        when Nonconvex_Objective => False)
   with
     Global => null,
     Pre    => Result.Num_Vars = Model.Num_Vars;

   ---------------
   -- Knapsack --
   ---------------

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
       and then Copies'First = 1 and then Copies'Last = Model.Num_Vars;

   ---------------------
   -- Lot assignment --
   ---------------------

   --  Each lot goes to one line; a line takes lots up to its capacity.
   --  Variable Choice (Num_Lines, Lot, Line) is 1 if Lot goes to Line.

   function Choice (Num_Lines, Lot, Line : Index) return Positive is
     ((Lot - 1) * Num_Lines + Line)
   with
     Global => null,
     Pre    => Line <= Num_Lines and then Lot <= Max_Dimension / Num_Lines,
     Post   => Choice'Result <= Lot * Num_Lines;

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
       and then Model.Num_Rows = Cost'Last (1) + Cost'Last (2);

   --------------------
   -- Cutting stock --
   --------------------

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
   --  but one (the last row is for the search), or if the search took more
   --  than Max_Steps. Each cut turns Kerf of the length into chips.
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
       and then Model.Num_Rows = Demand'Last;

private

   --  How a variable that is a fraction in a linear program becomes a whole
   --  number: Up and Down where no row can mind that
   type Rounding is (To_Nearest, Up, Down);
   type Rounding_Vector is array (Positive range <>) of Rounding;

   type Bound_Table is
     array (Positive range <>, Positive range <>) of Bound_Float;

   type Workspace
     (Num_Vars : Index; Num_Rows : Dimension; Max_Nodes : Index) is
   record
      --  The problem with the bounds of the node at hand
      Node    : Dense_Problem (Num_Vars, Num_Rows);
      Simplex : LP.Workspace (Num_Vars, Num_Rows);
      Answer  : Solution (Num_Vars, Num_Rows);

      --  The open nodes: their boxes, and what is known to bound their
      --  objective values from below (as a minimization)
      Low, High : Bound_Table (1 .. Max_Nodes, 1 .. Num_Vars) :=
        [others => [others => 0.0]];
      Floor     : Vector (1 .. Max_Nodes) := [others => 0.0];

      --  A point to try
      Point     : Vector (1 .. Num_Vars) := [others => 0.0];
      Roundings : Rounding_Vector (1 .. Num_Vars) := [others => To_Nearest];
   end record;

end Optimization.MIP;
