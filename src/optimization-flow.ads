pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Spec.Flow;
with Optimization.Types;

--  Assignments, network flows and transportation in 64-bit integers: no
--  rounding, no tolerance, and a proof that each answer is the best one there
--  is.
--
--  The postconditions say that the answer meets every constraint and that its
--  prices (the dual potentials) leave no cheaper one; the theorems in
--  Optimization.Spec.Flow.Lemmas say why that is so.
package Optimization.Flow
  with SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   use Optimization.Types;
   use type Spec.Flow.Integer_Value;

   -----------------
   -- Assignments --
   -----------------

   --  Memory for Solve_Assignment. Its contents mean nothing to the caller.
   type Assignment_Workspace (Num_Cols : Dimension) is private;

   --  Gives each row a column of its own at the least total cost, in at most
   --  Num_Rows * Num_Rows * Num_Cols steps (successive shortest paths). There
   --  must be as many columns as rows or more; transpose the matrix
   --  otherwise. A pair that must not be used gets a cost that is larger than
   --  any total without it.
   procedure Solve_Assignment
     (Cost   : Cost_Matrix;
      Work   : out Assignment_Workspace;
      Answer : out Assignment)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Cost'Last (1) = Answer.Num_Rows
       and then Cost'Last (2) = Answer.Num_Cols
       and then Answer.Num_Rows <= Answer.Num_Cols
       and then Work.Num_Cols = Answer.Num_Cols,
     Post   => Spec.Flow.Is_Assignment (Answer.Col_Of, Answer.Num_Cols)
       and then Spec.Flow.Proves_Least (Cost, Answer);

   -------------------
   -- Network flows --
   -------------------

   --  Memory for Solve and Verify
   type Flow_Workspace (Num_Nodes, Num_Arcs : Dimension) is private;

   --  The flow of least cost, by successive shortest paths: each augmentation
   --  sends as much as possible along the cheapest path from a node with a
   --  supply to one that needs it. Status:
   --    Optimal_Verified: Flow is a flow, and Potential proves it the cheapest
   --    Infeasible_Verified: Cut shows that there is no flow
   --    Iteration_Limit: more than Max_Augmentations are needed, and Continue
   --      goes on from there
   --    Invalid_Model: not Is_Valid (Net), or the cost of the flow, added up
   --      arc by arc, gets beyond 4 * 10 ** 18 in size. A larger unit for the
   --      costs helps then.
   --    Numerical_Difficulties: the exact check of the answer failed. No
   --      network is known that leads to this, but only the check is proved,
   --      not that the search always passes it.
   procedure Solve
     (Net               : Network;
      Work              : out Flow_Workspace;
      Answer            : out Flow_Solution;
      Max_Augmentations : Natural := 1_000_000)
   with
     Global => null,
     Pre    => Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Answer.Num_Nodes = Net.Num_Nodes
       and then Answer.Num_Arcs = Net.Num_Arcs,
     Post   => Answer.Iterations <= Max_Augmentations
       and then Is_Proved (Net, Answer)
       and then Is_Stopped (Work) = (Answer.Status = Iteration_Limit);

   --  The last call with Work ended at its limit, and Continue goes on from
   --  there.
   function Is_Stopped (Work : Flow_Workspace) return Boolean
   with Global => null;

   --  Goes on where the last call with Work stopped, and finds the answer that
   --  a single call would have found. So the caller can look at a clock
   --  between two parts of the work, or at a flag that says to stop:
   --
   --    Solve (Net, Work, Answer, Max_Augmentations => 100);
   --    while Is_Stopped (Work) and then Clock < Deadline loop
   --       Continue (Net, Work, Answer, Max_Augmentations => 100);
   --    end loop;
   --
   --  Answer.Iterations are those of this call alone. Net must be that of the
   --  call that stopped; the answer is checked against it in any case. If no
   --  call stopped, this is the same as Solve.
   procedure Continue
     (Net               : Network;
      Work              : in out Flow_Workspace;
      Answer            : out Flow_Solution;
      Max_Augmentations : Natural := 1_000_000)
   with
     Global => null,
     Pre    => Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Answer.Num_Nodes = Net.Num_Nodes
       and then Answer.Num_Arcs = Net.Num_Arcs,
     Post   => Answer.Iterations <= Max_Augmentations
       and then Is_Proved (Net, Answer)
       and then Is_Stopped (Work) = (Answer.Status = Iteration_Limit);

   --  Answer is what its status says.
   function Is_Proved (Net : Network; Answer : Flow_Solution) return Boolean
   is
     (case Answer.Status is
         when Optimal_Verified    =>
           Is_Valid (Net) and then Spec.Flow.Proves_Least_Flow (Net, Answer),
         when Infeasible_Verified =>
           Is_Valid (Net)
           and then Spec.Flow.Proves_No_Flow (Net, Answer.Cut),
         when Iteration_Limit | Invalid_Model | Numerical_Difficulties =>
           True,
         when Feasible_Suboptimal | Unbounded_Verified
            | Nonconvex_Objective => False)
   with
     Ghost,
     Global => null,
     Pre    => Same_Shape (Net, Answer);

   --  Checks in exact arithmetic that Answer, from any solver, is what its
   --  status (Optimal_Verified or Infeasible_Verified) says.
   procedure Verify
     (Net      : Network;
      Answer   : Flow_Solution;
      Work     : out Flow_Workspace;
      Verified : out Boolean)
   with
     Global => null,
     Pre    => Same_Shape (Net, Answer)
       and then Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs,
     Post   =>
       (if Verified
        then Is_Valid (Net)
          and then
          (case Answer.Status is
             when Optimal_Verified    =>
               Spec.Flow.Proves_Least_Flow (Net, Answer),
             when Infeasible_Verified =>
               Spec.Flow.Proves_No_Flow (Net, Answer.Cut),
             when others              => False));

   --------------------
   -- Transportation --
   --------------------

   --  Goods go from sources, each with a supply of them, to destinations,
   --  each with a demand, at a cost per unit for each pair. In the network
   --  for this, source I is node I and destination J node Num_Sources + J;
   --  the last node takes the supplies that nobody needs, for nothing.

   function Num_Nodes (Num_Sources, Num_Destinations : Dimension)
      return Positive
   is
     (Num_Sources + Num_Destinations + 1)
   with Global => null;

   --  Whether the arcs of such a network fit into one
   function Is_Size (Num_Sources, Num_Destinations : Dimension) return Boolean
   is
     (Num_Sources >= 1
      and then Num_Destinations in 1 .. Max_Dimension / 2 - 1
      and then
        Int64 (Num_Sources) * (Int64 (Num_Destinations) + 1) <= Max_Dimension)
   with Global => null;

   function Num_Arcs (Num_Sources, Num_Destinations : Dimension) return Index
   is
     (Num_Sources * (Num_Destinations + 1))
   with
     Global => null,
     Pre    => Is_Size (Num_Sources, Num_Destinations);

   --  The arc from a source to a destination: its flow is what goes there.
   --  For Destination = Num_Destinations + 1, what the source keeps
   function Route
     (Num_Sources, Num_Destinations : Dimension;
      Source, Destination           : Index) return Index
   is
     ((Source - 1) * (Num_Destinations + 1) + Destination)
   with
     Global => null,
     Pre    => Is_Size (Num_Sources, Num_Destinations)
       and then Source <= Num_Sources
       and then Destination <= Num_Destinations + 1,
     Post   => Route'Result <= Num_Arcs (Num_Sources, Num_Destinations);

   --  The sum of the first amounts, up to Last
   function Total_Of
     (Amounts : Flow_Vector; Last : Natural) return Spec.Flow.Integer_Value
   is
     (if Last = 0 then 0
      else Total_Of (Amounts, Last - 1) + Spec.Flow.Big (Amounts (Last)))
   with
     Ghost,
     Global => null,
     Pre    => Amounts'First = 1 and then Last <= Amounts'Last,
     Subprogram_Variant => (Decreases => Last);

   --  The network for these goods. Good is False if the supplies or the
   --  demands add up to more than Max_Flow.
   procedure Set_Transportation
     (Cost           : Cost_Matrix;
      Supply, Demand : Flow_Vector;
      Net            : out Network;
      Good           : out Boolean)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Supply'First = 1 and then Demand'First = 1
       and then Cost'Last (1) in Dimension and then Cost'Last (2) in Dimension
       and then Supply'Last = Cost'Last (1)
       and then Demand'Last = Cost'Last (2)
       and then Is_Size (Supply'Last, Demand'Last)
       and then Net.Num_Nodes = Num_Nodes (Supply'Last, Demand'Last)
       and then Net.Num_Arcs = Num_Arcs (Supply'Last, Demand'Last),
     Post   => Is_Valid (Net)
       and then
       (for all I in Supply'Range =>
          (for all J in 1 .. Demand'Last + 1 =>
             Is_Route
               (Cost, Supply, Demand, Net, I, J,
                Route (Supply'Last, Demand'Last, I, J))))
       and then
       Good = (Total_Of (Supply, Supply'Last) <= Spec.Flow.Big (Max_Flow)
               and then
               Total_Of (Demand, Demand'Last) <= Spec.Flow.Big (Max_Flow))
       and then
       (if Good
        then (for all I in Supply'Range => Net.Supply (I) = Supply (I))
          and then (for all J in Demand'Range =>
                      Net.Supply (Supply'Last + J) = -Demand (J))
          and then
            Spec.Flow.Big (Net.Supply (Net.Num_Nodes))
              = Total_Of (Demand, Demand'Last)
                  - Total_Of (Supply, Supply'Last));

   --  Arc A leads from source I to destination J, or to the last node if
   --  there is no such destination.
   function Is_Route
     (Cost           : Cost_Matrix;
      Supply, Demand : Flow_Vector;
      Net            : Network;
      I, J, A        : Index) return Boolean
   is
     (Net.From (A) = I
      and then Net.To (A) = Supply'Last + J
      and then
      (if J <= Demand'Last
       then Net.Cost (A) = Cost (I, J)
         and then Net.Capacity (A) = Int64'Min (Supply (I), Demand (J))
       else Net.Cost (A) = 0 and then Net.Capacity (A) = Supply (I)))
   with
     Ghost,
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Supply'First = 1 and then Demand'First = 1
       and then Supply'Last = Cost'Last (1)
       and then Demand'Last = Cost'Last (2)
       and then Supply'Last in Index and then Demand'Last in Index
       and then I <= Supply'Last
       and then J <= Demand'Last + 1
       and then A <= Net.Num_Arcs;

private

   subtype Slack_Value is Int64 range 0 .. 8 * Max_Cost;
   type Slack_Vector is array (Positive range <>) of Slack_Value;

   --  The tree of shortest paths from the row that is being added
   type Assignment_Workspace (Num_Cols : Dimension) is record
      --  What the cheapest edge from the tree to a column costs above the
      --  prices, and zero for a column of the tree
      Slack : Slack_Vector (1 .. Num_Cols);

      --  The column of the tree that this edge starts from; 0 is the new row,
      --  which has no column yet.
      Way   : Match_Vector (1 .. Num_Cols);

      --  When a column joined the tree; 0 if it did not
      Rank  : Match_Vector (1 .. Num_Cols);
   end record;

   type Flow_Workspace (Num_Nodes, Num_Arcs : Dimension) is record
      --  The arcs out of each node and those into it, as lists that start at
      --  First and go on from A at Next (A), which is less than A; 0 ends
      --  them.
      First_Out, First_In : Match_Vector (1 .. Num_Nodes) := [others => 0];
      Next_Out, Next_In   : Match_Vector (1 .. Num_Arcs) := [others => 0];

      --  What a node still has to send away, or needs if negative
      Excess     : Potential_Vector (1 .. Num_Nodes) := [others => 0];

      --  The search for the cheapest path: the cost of getting to a node
      --  above the prices, the arc that leads there (0 at the start), whether
      --  that takes back flow from the arc, and whether the cost is final
      Distance   : Potential_Vector (1 .. Num_Nodes) := [others => 0];
      Arc        : Match_Vector (1 .. Num_Nodes) := [others => 0];
      Backward   : Node_Set (1 .. Num_Nodes) := [others => False];
      Settled    : Node_Set (1 .. Num_Nodes) := [others => False];

      --  The flow and the prices so far if the limit ended the last call
      Is_Stopped : Boolean := False;
      Flow       : Flow_Vector (1 .. Num_Arcs) := [others => 0];
      Potential  : Potential_Vector (1 .. Num_Nodes) := [others => 0];
   end record;

   function Is_Stopped (Work : Flow_Workspace) return Boolean is
     (Work.Is_Stopped);

end Optimization.Flow;
