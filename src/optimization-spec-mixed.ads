pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Ada.Numerics.Big_Numbers.Big_Integers;

--  What the answer to a mixed-integer program says about all points.
--
--  "For all points" is something to prove, not to try out: a program that
--  ran it would not end. So only contracts that the source itself marks as
--  ignored use this package, and no build runs it, not even the one for the
--  tests.
package Optimization.Spec.Mixed
  with Ghost, SPARK_Mode, Always_Terminates
is
   use Ada.Numerics.Big_Numbers.Big_Integers;

   type Integer_Vector is array (Positive range <>) of Valid_Big_Integer;

   --  X and, for the variables that must be whole numbers, which ones they
   --  are
   type Point (Num_Vars : Index := 1) is record
      X     : Real_Vector (1 .. Num_Vars);
      Whole : Integer_Vector (1 .. Num_Vars);
   end record;

   --  "for all P in Every_Point" is about all points of all sizes: for
   --  GNATprove, about every P for which Has_Element holds.
   type Point_Set is null record
   with
     Iterable => (First => First, Next => Next, Has_Element => Has_Element);

   function First (Dummy : Point_Set) return Point is
     (Num_Vars => 1, X => [0.0], Whole => [0])
   with Global => null;

   function Next (Dummy : Point_Set; P : Point) return Point is (P)
   with Global => null;

   function Has_Element (Dummy : Point_Set; Dummy_P : Point) return Boolean is
     (True)
   with Global => null;

   Every_Point : constant Point_Set := (null record);

   --  Less is better, also for a maximization.
   function Value_Of (Model : Mixed_Problem; P : Point) return Real is
     (Dot (Min_Cost (Model.Linear), P.X, Model.Num_Vars))
   with
     Global => null,
     Pre    => P.Num_Vars = Model.Num_Vars;

   --  P satisfies the constraints and has whole numbers where it must, both
   --  without any tolerance.
   function Is_Solution (Model : Mixed_Problem; P : Point) return Boolean is
     (P.Num_Vars = Model.Num_Vars
      and then Is_Feasible (Model.Linear, P.X, 0.0)
      and then
      (for all J in 1 .. Model.Num_Vars =>
         (if Model.Is_Integer (J)
          then P.X (J) = To_Big_Real (P.Whole (J)))))
   with Global => null;

   ---------------------------
   -- The nodes of a search --
   ---------------------------

   --  A node is the same problem with other bounds of the variables.
   function Is_Node_Of (Linear, Node : Dense_Problem) return Boolean is
     (Node.Num_Vars = Linear.Num_Vars
      and then Node.Num_Rows = Linear.Num_Rows
      and then Node.Sense = Linear.Sense
      and then
      (for all J in 1 .. Linear.Num_Vars => Node.Cost (J) = Linear.Cost (J))
      and then
      (for all I in 1 .. Linear.Num_Rows =>
         Node.Row_Min (I) = Linear.Row_Min (I)
         and then Node.Row_Max (I) = Linear.Row_Max (I)
         and then
         (for all J in 1 .. Linear.Num_Vars =>
            Node.A (I, J) = Linear.A (I, J))))
   with Global => null;

   function Is_In_Box (Low, High : Bound_Vector; X : Real_Vector)
      return Boolean
   is
     (for all J in X'Range =>
        Exact (Low (J)) <= X (J) and then X (J) <= Exact (High (J)))
   with
     Global => null,
     Pre    => Low'First = 1 and then High'First = 1 and then X'First = 1
       and then Low'Last = X'Last and then High'Last = X'Last;

   ------------------------
   -- What answers claim --
   ------------------------

   --  No solution has a better objective value than Bound.
   function Is_Bound
     (Model : Mixed_Problem; Bound : Finite_Float) return Boolean
   is
     (for all P in Every_Point =>
        (if Is_Solution (Model, P)
         then Value_Of (Model, P) >= Oriented (Model.Linear.Sense, Bound)))
   with Global => null;

   function Has_No_Solution (Model : Mixed_Problem) return Boolean is
     (for all P in Every_Point => not Is_Solution (Model, P))
   with Global => null;

   --  What the status of an answer claims about the solutions that it does
   --  not show
   function Holds_For_All
     (Model : Mixed_Problem; Result : Mixed_Solution) return Boolean
   is
     (case Result.Status is
        when Optimal_Verified | Feasible_Suboptimal =>
          Is_Bound (Model, Result.Dual_Bound),
        when Infeasible_Verified => Has_No_Solution (Model),
        when others => True)
   with Global => null;

end Optimization.Spec.Mixed;
