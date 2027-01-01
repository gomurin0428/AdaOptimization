pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  The numbers, arrays and problems that the solvers and the certificate
--  checks share. Everything has a size fixed by its bounds or discriminants,
--  so that a caller chooses where it lives: on the stack, in static memory or
--  in a buffer of its own. A problem that is only declared is the simplest one
--  of its size: variables of zero or more, no costs, and rows without bounds.
package Optimization.Types
  with Pure, SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   --  The most variables or rows a problem can have. It keeps sums of sizes
   --  within Integer; the memory a problem needs sets the practical limit.
   Max_Dimension : constant := 2 ** 20;
   subtype Dimension is Natural range 0 .. Max_Dimension;
   subtype Index is Positive range 1 .. Max_Dimension;

   --------------------
   -- Floating point --
   --------------------

   --  No infinity and no NaN: a product of two finite values and the sums
   --  that the solvers build stay far below Long_Float'Last.
   subtype Finite_Float is Long_Float range -1.0E150 .. 1.0E150;

   --  The coefficients of a problem
   Max_Coefficient : constant := 1.0E15;
   subtype Coeff_Float is
     Long_Float range -Max_Coefficient .. Max_Coefficient;

   --  A bound of this size or more is no bound, as in many other solvers and
   --  modelling tools; some write a larger number.
   Infinity_Bound : constant := 1.0E20;
   subtype Bound_Float is Long_Float range -1.0E30 .. 1.0E30;

   function Has_Lower (Lower : Bound_Float) return Boolean is
     (Lower > -Infinity_Bound);

   function Has_Upper (Upper : Bound_Float) return Boolean is
     (Upper < Infinity_Bound);

   subtype Tolerance_Value is Long_Float range 1.0E-14 .. 1.0E-2;

   --  Primal: how far a point may violate a constraint, relative to the size
   --  of its bound where that is above one. Gap: the distance between the
   --  objective and its proved bound, relative to the objective where that is
   --  above one. Rounding: how much of a sum has to be left if it is to count
   --  as more than a rounding error, relative to the sizes of its terms. Two
   --  things need it: the proofs about variables that lack a bound, where a
   --  reduced cost must not have the wrong sign, which the bound would make up
   --  for; and the rows of whole numbers in a mixed-integer program
   --  (Spec.Close_Give).
   type Tolerances is record
      Primal   : Tolerance_Value := 1.0E-7;
      Rounding : Tolerance_Value := 1.0E-11;
      Gap      : Tolerance_Value := 1.0E-7;
   end record;

   Default_Tolerances : constant Tolerances :=
     (Primal => 1.0E-7, Rounding => 1.0E-11, Gap => 1.0E-7);

   type Vector is array (Positive range <>) of Finite_Float;
   type Coeff_Vector is array (Positive range <>) of Coeff_Float;
   type Bound_Vector is array (Positive range <>) of Bound_Float;
   type Matrix is
     array (Positive range <>, Positive range <>) of Coeff_Float;

   ---------------------
   -- Linear programs --
   ---------------------

   --  Minimize (or maximize) Cost * X subject to
   --    Row_Min <= A * X <= Row_Max and Lower <= X <= Upper.
   --  A bound of Infinity_Bound or more in size is absent; Row_Min = Row_Max
   --  makes an equation.
   type Dense_Problem (Num_Vars : Index; Num_Rows : Dimension) is record
      Sense   : Objective_Sense := Minimize;
      Cost    : Coeff_Vector (1 .. Num_Vars) := [others => 0.0];
      Lower   : Bound_Vector (1 .. Num_Vars) := [others => 0.0];
      Upper   : Bound_Vector (1 .. Num_Vars) := [others => Infinity_Bound];
      A       : Matrix (1 .. Num_Rows, 1 .. Num_Vars) :=
        [others => [others => 0.0]];
      Row_Min : Bound_Vector (1 .. Num_Rows) := [others => -Infinity_Bound];
      Row_Max : Bound_Vector (1 .. Num_Rows) := [others => Infinity_Bound];
   end record;

   --  No bounds that contradict each other, and none that no number meets
   function Is_Valid (Model : Dense_Problem) return Boolean is
     ((for all J in 1 .. Model.Num_Vars =>
         Model.Lower (J) <= Model.Upper (J)
         and then Has_Upper (Model.Lower (J))
         and then Has_Lower (Model.Upper (J)))
      and then
      (for all I in 1 .. Model.Num_Rows =>
         Model.Row_Min (I) <= Model.Row_Max (I)
         and then Has_Upper (Model.Row_Min (I))
         and then Has_Lower (Model.Row_Max (I))));

   --  Dual_Bound where none is known: no value is better than this.
   function Unknown_Bound (Sense : Objective_Sense) return Finite_Float is
     (if Sense = Minimize then Finite_Float'First else Finite_Float'Last);

   --  What a solver answers for a linear or quadratic program. Which parts
   --  mean something depends on Status; the others are zero.
   type Solution (Num_Vars : Index; Num_Rows : Dimension) is record
      Status     : Solve_Status := Invalid_Model;
      Iterations : Natural := 0;

      --  Optimal_Verified: the best objective value, the point that has it,
      --  and for each row the rate at which that value changes with the bound
      --  the row is held at (zero for a row that is not held). Dual_Bound: no
      --  feasible point is better than this (docs/formulations.md).
      --  Feasible_Suboptimal: a feasible point and its objective value.
      --  Dual_Bound is Unknown_Bound then.
      Objective  : Finite_Float := 0.0;
      Dual_Bound : Finite_Float := 0.0;
      X          : Vector (1 .. Num_Vars) := [others => 0.0];
      Row_Dual   : Vector (1 .. Num_Rows) := [others => 0.0];

      --  Infeasible_Verified: multipliers of the rows whose sum contradicts
      --  the bounds of the variables
      Farkas     : Vector (1 .. Num_Rows) := [others => 0.0];

      --  Unbounded_Verified: X is feasible, and stays so (within the
      --  tolerances) along this direction, in which the objective improves
      Ray        : Vector (1 .. Num_Vars) := [others => 0.0];
   end record;

   function Same_Shape
     (Model : Dense_Problem; Answer : Solution) return Boolean
   is
     (Answer.Num_Vars = Model.Num_Vars
      and then Answer.Num_Rows = Model.Num_Rows);

   ------------------------
   -- Quadratic programs --
   ------------------------

   --  Minimize X * Q * X / 2 + Linear.Cost * X subject to the constraints of
   --  Linear, whose Sense must be Minimize. Q must be symmetric and positive
   --  semidefinite.
   type Quadratic_Problem (Num_Vars : Index; Num_Rows : Dimension) is record
      Q      : Matrix (1 .. Num_Vars, 1 .. Num_Vars) :=
        [others => [others => 0.0]];
      Linear : Dense_Problem (Num_Vars, Num_Rows);
   end record;

   function Is_Symmetric (Q : Matrix) return Boolean is
     (Q'First (1) = Q'First (2)
      and then Q'Last (1) = Q'Last (2)
      and then (for all I in Q'Range (1) =>
                  (for all J in Q'Range (2) => Q (I, J) = Q (J, I))));

   function Is_Valid (Model : Quadratic_Problem) return Boolean is
     (Model.Linear.Sense = Minimize
      and then Is_Valid (Model.Linear)
      and then Is_Symmetric (Model.Q));

   ----------------------------
   -- Mixed-integer programs --
   ----------------------------

   type Flag_Vector is array (Positive range <>) of Boolean;

   --  A linear program in which the variables that Is_Integer marks take
   --  whole numbers only. Those need two bounds, of at most Max_Integer in
   --  size, so that a search over their values ends.
   Max_Integer : constant := 1.0E9;

   type Mixed_Problem (Num_Vars : Index; Num_Rows : Dimension) is record
      Is_Integer : Flag_Vector (1 .. Num_Vars) := [others => False];
      Linear     : Dense_Problem (Num_Vars, Num_Rows);
   end record;

   function Is_Valid (Model : Mixed_Problem) return Boolean is
     (Is_Valid (Model.Linear)
      and then
      (for all J in 1 .. Model.Num_Vars =>
         (if Model.Is_Integer (J)
          then Model.Linear.Lower (J) >= -Max_Integer
            and then Model.Linear.Upper (J) <= Max_Integer)));

   function Is_Whole (X : Long_Float) return Boolean is
     (Long_Float'Floor (X) = X);

   --  All variables of row I must be whole numbers.
   function Is_Whole_Row (Model : Mixed_Problem; I : Index) return Boolean is
     (for all J in 1 .. Model.Num_Vars =>
        Model.Is_Integer (J) or else Model.Linear.A (I, J) = 0.0)
   with Pre => I <= Model.Num_Rows;

   --  The variables that must be whole numbers are, exactly, and they are
   --  within their bounds without any tolerance.
   function Has_Whole_Numbers
     (Model : Mixed_Problem; X : Vector) return Boolean
   is
     (for all J in 1 .. Model.Num_Vars =>
        (if Model.Is_Integer (J)
         then Is_Whole (X (J))
           and then X (J) in Model.Linear.Lower (J) .. Model.Linear.Upper (J)))
   with Pre => X'First = 1 and then X'Last = Model.Num_Vars;

   --  What the branch-and-bound method answers
   type Mixed_Solution (Num_Vars : Index) is record
      --  As in Solution, what the status says nothing about is zero.
      Status     : Solve_Status := Invalid_Model;

      --  The linear programs solved, and the pivots that they took
      Nodes      : Natural := 0;
      Iterations : Natural := 0;

      --  Optimal_Verified and Feasible_Suboptimal: the best point found, its
      --  objective value, and a bound that no feasible point is better than
      --  (Finite_Float'Last in size if the search ended without one)
      Objective  : Finite_Float := 0.0;
      Dual_Bound : Finite_Float := 0.0;
      X          : Vector (1 .. Num_Vars) := [others => 0.0];

      --  Unbounded_Verified: the objective improves without end from X along
      --  this direction, which leaves the whole numbers alone.
      Ray        : Vector (1 .. Num_Vars) := [others => 0.0];
   end record;

   ---------------------
   -- Sparse matrices --
   ---------------------

   subtype Entry_Count is Natural range 0 .. 2 ** 28;
   type Offset_Vector is array (Natural range <>) of Entry_Count;
   type Index_Vector is array (Positive range <>) of Index;

   --  Compressed sparse columns: column J has the entries
   --  Col_End (J - 1) + 1 .. Col_End (J), by increasing row. Everything else
   --  is zero. Optimization.Sparse makes a dense matrix of it.
   type Sparse_Matrix
     (Num_Rows, Num_Cols : Dimension; Num_Entries : Entry_Count) is
   record
      Col_End : Offset_Vector (0 .. Num_Cols) := [others => 0];
      Row     : Index_Vector (1 .. Num_Entries) := [others => 1];
      Value   : Coeff_Vector (1 .. Num_Entries) := [others => 0.0];
   end record;

   function Is_Well_Formed (S : Sparse_Matrix) return Boolean is
     (S.Col_End (0) = 0
      and then S.Col_End (S.Num_Cols) = S.Num_Entries
      and then (for all J in 1 .. S.Num_Cols =>
                  S.Col_End (J - 1) <= S.Col_End (J)
                  and then S.Col_End (J) <= S.Num_Entries)
      and then (for all K in 1 .. S.Num_Entries => S.Row (K) <= S.Num_Rows)
      and then (for all J in 1 .. S.Num_Cols =>
                  (for all K in S.Col_End (J - 1) + 2 .. S.Col_End (J) =>
                     S.Row (K - 1) < S.Row (K))));

   ---------------------------
   -- Assignments and flows --
   ---------------------------

   --  These are solved in integers, without any rounding. The limits keep
   --  every sum of the solvers within 64 bits.
   type Int64 is range -2 ** 63 .. 2 ** 63 - 1;

   Max_Cost : constant := 10 ** 12;
   subtype Cost_Value is Int64 range -Max_Cost .. Max_Cost;
   type Cost_Matrix is
     array (Positive range <>, Positive range <>) of Cost_Value;

   --  For each row its column, or for each column its row; 0 for none
   type Match_Vector is array (Positive range <>) of Dimension;

   --  The prices (dual potentials) of the rows and the columns
   subtype Price_Value is Int64 range -4 * Max_Cost .. 4 * Max_Cost;
   type Price_Vector is array (Positive range <>) of Price_Value;

   --  Each of the rows has a column of its own.
   type Assignment (Num_Rows, Num_Cols : Dimension) is record
      Col_Of    : Match_Vector (1 .. Num_Rows) := [others => 0];
      Row_Of    : Match_Vector (1 .. Num_Cols) := [others => 0];
      Row_Price : Price_Vector (1 .. Num_Rows) := [others => 0];
      Col_Price : Price_Vector (1 .. Num_Cols) := [others => 0];
      Total     : Int64 := 0;
   end record;

   Max_Flow : constant := 10 ** 12;
   subtype Flow_Value is Int64 range 0 .. Max_Flow;
   type Flow_Vector is array (Positive range <>) of Flow_Value;

   --  What a node adds to the flow, or takes out of it if negative
   subtype Supply_Value is Int64 range -Max_Flow .. Max_Flow;
   type Supply_Vector is array (Positive range <>) of Supply_Value;
   type Cost_Vector is array (Positive range <>) of Cost_Value;

   --  Arc A carries up to Capacity (A) units from node From (A) to node
   --  To (A), for Cost (A) each. Several arcs may join the same two nodes,
   --  and the flow has to take every node's supply where it is needed.
   type Network (Num_Nodes, Num_Arcs : Dimension) is record
      Supply   : Supply_Vector (1 .. Num_Nodes) := [others => 0];
      From     : Index_Vector (1 .. Num_Arcs) := [others => 1];
      To       : Index_Vector (1 .. Num_Arcs) := [others => 1];
      Capacity : Flow_Vector (1 .. Num_Arcs) := [others => 0];
      Cost     : Cost_Vector (1 .. Num_Arcs) := [others => 0];
   end record;

   function Is_Valid (Net : Network) return Boolean is
     (for all A in 1 .. Net.Num_Arcs =>
        Net.From (A) <= Net.Num_Nodes and then Net.To (A) <= Net.Num_Nodes);

   --  The price of a unit at a node (a dual potential)
   subtype Potential_Value is Int64 range -4 * 10 ** 18 .. 4 * 10 ** 18;
   type Potential_Vector is array (Positive range <>) of Potential_Value;

   type Node_Set is array (Positive range <>) of Boolean;

   --  What Flow.Solve answers. The parts that Status does not mention are
   --  zero.
   type Flow_Solution (Num_Nodes, Num_Arcs : Dimension) is record
      Status     : Solve_Status := Invalid_Model;
      Iterations : Natural := 0;

      --  Optimal_Verified: the flow along each arc, its cost, and prices that
      --  prove that no flow costs less: an arc that is not full goes to a
      --  price that is no more than its own cost higher, and one that is not
      --  empty to a price that is no less than that higher.
      Flow       : Flow_Vector (1 .. Num_Arcs) := [others => 0];
      Potential  : Potential_Vector (1 .. Num_Nodes) := [others => 0];
      Total      : Int64 := 0;

      --  Infeasible_Verified: nodes that together supply more than the arcs
      --  out of them can carry, or need more than the arcs into them can
      Cut        : Node_Set (1 .. Num_Nodes) := [others => False];
   end record;

   function Same_Shape
     (Net : Network; Answer : Flow_Solution) return Boolean
   is
     (Answer.Num_Nodes = Net.Num_Nodes
      and then Answer.Num_Arcs = Net.Num_Arcs);

end Optimization.Types;
