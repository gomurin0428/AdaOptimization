pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Ada.Numerics.Big_Numbers.Big_Integers;

--  What the certificates of assignments and network flows mean, in exact
--  integer arithmetic
package Optimization.Spec.Flow
  with Ghost, SPARK_Mode, Always_Terminates
is
   use Ada.Numerics.Big_Numbers.Big_Integers;

   subtype Integer_Value is Valid_Big_Integer;

   package Int64_Conversions is new Signed_Conversions (Int64);

   function Big (X : Int64) return Integer_Value is
     (Int64_Conversions.To_Big_Integer (X))
   with Global => null;

   -----------------
   -- Assignments --
   -----------------

   --  Col_Of gives every row a column of its own.
   function Is_Assignment
     (Col_Of : Match_Vector; Num_Cols : Dimension) return Boolean
   is
     ((for all I in Col_Of'Range => Col_Of (I) in 1 .. Num_Cols)
      and then
      (for all I in Col_Of'Range =>
         (for all K in Col_Of'Range =>
            (if I /= K then Col_Of (I) /= Col_Of (K)))))
   with Global => null;

   --  Cost (1, Col_Of (1)) + ... + Cost (Last, Col_Of (Last))
   function Assignment_Cost
     (Cost : Cost_Matrix; Col_Of : Match_Vector; Last : Natural)
      return Integer_Value
   is
     (if Last = 0 then 0
      else Assignment_Cost (Cost, Col_Of, Last - 1)
             + Big (Cost (Last, Col_Of (Last))))
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Col_Of'First = 1
       and then Last <= Col_Of'Last and then Last <= Cost'Last (1)
       and then (for all I in 1 .. Last => Col_Of (I) in Cost'Range (2)),
     Subprogram_Variant => (Decreases => Last);

   --  Row_Of is the inverse of Col_Of for rows 1 .. Last, and the columns
   --  that none of them has are free.
   function Are_Matched
     (Col_Of, Row_Of : Match_Vector; Last : Natural) return Boolean
   is
     ((for all I in 1 .. Last =>
         Col_Of (I) in Row_Of'Range and then Row_Of (Col_Of (I)) = I)
      and then
      (for all J in Row_Of'Range =>
         Row_Of (J) <= Last
         and then (if Row_Of (J) /= 0 then Col_Of (Row_Of (J)) = J)))
   with
     Global => null,
     Pre    => Col_Of'First = 1 and then Row_Of'First = 1
       and then Last <= Col_Of'Last;

   --  The prices of a row and a column never exceed their cost.
   function Never_Exceed
     (Cost                 : Cost_Matrix;
      Row_Price, Col_Price : Price_Vector;
      Last                 : Natural) return Boolean
   is
     (for all I in 1 .. Last =>
        (for all J in Cost'Range (2) =>
           Row_Price (I) + Col_Price (J) <= Cost (I, J)))
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Row_Price'First = 1 and then Col_Price'First = 1
       and then Col_Price'Last = Cost'Last (2)
       and then Last <= Cost'Last (1) and then Last <= Row_Price'Last;

   --  They are equal to it where the row has the column.
   function Are_Paid
     (Cost                 : Cost_Matrix;
      Col_Of               : Match_Vector;
      Row_Price, Col_Price : Price_Vector;
      Last                 : Natural) return Boolean
   is
     (for all I in 1 .. Last =>
        Col_Of (I) in Cost'Range (2)
        and then Row_Price (I) + Col_Price (Col_Of (I))
                   = Cost (I, Col_Of (I)))
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Col_Of'First = 1
       and then Row_Price'First = 1 and then Col_Price'First = 1
       and then Col_Price'Last = Cost'Last (2)
       and then Last <= Cost'Last (1) and then Last <= Row_Price'Last
       and then Last <= Col_Of'Last;

   --  No column has a price above zero, and a free one has none.
   function Free_At_Zero
     (Row_Of : Match_Vector; Col_Price : Price_Vector) return Boolean
   is
     (for all J in Row_Of'Range =>
        Col_Price (J) <= 0
        and then (if Row_Of (J) = 0 then Col_Price (J) = 0))
   with
     Global => null,
     Pre    => Row_Of'First = Col_Price'First
       and then Row_Of'Last = Col_Price'Last;

   function Same_Shape
     (Cost : Cost_Matrix; Answer : Assignment) return Boolean
   is
     (Cost'First (1) = 1 and then Cost'First (2) = 1
      and then Cost'Last (1) = Answer.Num_Rows
      and then Cost'Last (2) = Answer.Num_Cols)
   with Global => null;

   --  Answer assigns every row, costs Total, and has prices that prove that
   --  no assignment costs less (Theorem_Least_Assignment).
   function Proves_Least
     (Cost : Cost_Matrix; Answer : Assignment) return Boolean
   is
     (Are_Matched (Answer.Col_Of, Answer.Row_Of, Answer.Num_Rows)
      and then
      Never_Exceed
        (Cost, Answer.Row_Price, Answer.Col_Price, Answer.Num_Rows)
      and then
      Are_Paid
        (Cost, Answer.Col_Of, Answer.Row_Price, Answer.Col_Price,
         Answer.Num_Rows)
      and then Free_At_Zero (Answer.Row_Of, Answer.Col_Price)
      and then
      Big (Answer.Total)
        = Assignment_Cost (Cost, Answer.Col_Of, Answer.Num_Rows))
   with
     Global => null,
     Pre    => Same_Shape (Cost, Answer);

   -------------------
   -- Network flows --
   -------------------

   --  What leaves node V along the arcs 1 .. Last, less what arrives
   function Net_Flow
     (Net  : Network;
      Flow : Flow_Vector;
      V    : Positive;
      Last : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Net_Flow (Net, Flow, V, Last - 1)
             + (if Net.From (Last) = V then Big (Flow (Last)) else 0)
             - (if Net.To (Last) = V then Big (Flow (Last)) else 0))
   with
     Global => null,
     Pre    => Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Last <= Net.Num_Arcs,
     Subprogram_Variant => (Decreases => Last);

   --  Every arc is within its capacity, and every node passes on what it
   --  gets and supplies.
   function Is_Flow (Net : Network; Flow : Flow_Vector) return Boolean is
     (Flow'First = 1 and then Flow'Last = Net.Num_Arcs
      and then
      (for all A in 1 .. Net.Num_Arcs => Flow (A) <= Net.Capacity (A))
      and then
      (for all V in 1 .. Net.Num_Nodes =>
         Net_Flow (Net, Flow, V, Net.Num_Arcs) = Big (Net.Supply (V))))
   with Global => null;

   --  Cost (1) * Flow (1) + ... + Cost (Last) * Flow (Last)
   function Flow_Cost
     (Net : Network; Flow : Flow_Vector; Last : Natural)
      return Integer_Value
   is
     (if Last = 0 then 0
      else Flow_Cost (Net, Flow, Last - 1)
             + Big (Net.Cost (Last)) * Big (Flow (Last)))
   with
     Global => null,
     Pre    => Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Last <= Net.Num_Arcs,
     Subprogram_Variant => (Decreases => Last);

   --  What arc A costs more than the difference of the prices that it joins
   function Reduced_Cost
     (Net : Network; Potential : Potential_Vector; A : Positive) return Int64
   is
     (Net.Cost (A)
        + (Potential (Net.From (A)) - Potential (Net.To (A))))
   with
     Global => null,
     Pre    => Is_Valid (Net) and then A <= Net.Num_Arcs
       and then Potential'First = 1 and then Potential'Last = Net.Num_Nodes;

   --  An arc that is not full is not worth more than its cost, and one that
   --  is not empty is worth its cost.
   function Are_Complementary
     (Net : Network; Flow : Flow_Vector; Potential : Potential_Vector)
      return Boolean
   is
     (for all A in 1 .. Net.Num_Arcs =>
        (if Flow (A) < Net.Capacity (A)
         then Reduced_Cost (Net, Potential, A) >= 0)
        and then
        (if Flow (A) > 0 then Reduced_Cost (Net, Potential, A) <= 0))
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Potential'First = 1 and then Potential'Last = Net.Num_Nodes;

   --  Answer.Flow is a flow, costs Total, and has prices that prove that no
   --  flow costs less (Theorem_Least_Flow).
   function Proves_Least_Flow
     (Net : Network; Answer : Flow_Solution) return Boolean
   is
     (Is_Flow (Net, Answer.Flow)
      and then Are_Complementary (Net, Answer.Flow, Answer.Potential)
      and then
      Big (Answer.Total) = Flow_Cost (Net, Answer.Flow, Net.Num_Arcs))
   with
     Global => null,
     Pre    => Is_Valid (Net) and then Same_Shape (Net, Answer);

   --  What the nodes of Cut among 1 .. Last supply together
   function Cut_Supply
     (Net : Network; Cut : Node_Set; Last : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Cut_Supply (Net, Cut, Last - 1)
             + (if Cut (Last) then Big (Net.Supply (Last)) else 0))
   with
     Global => null,
     Pre    => Cut'First = 1 and then Cut'Last = Net.Num_Nodes
       and then Last <= Net.Num_Nodes,
     Subprogram_Variant => (Decreases => Last);

   --  What the arcs among 1 .. Last out of Cut can carry (or those into it)
   function Cut_Capacity
     (Net : Network; Cut : Node_Set; Outward : Boolean; Last : Natural)
      return Integer_Value
   is
     (if Last = 0 then 0
      else Cut_Capacity (Net, Cut, Outward, Last - 1)
             + (if Cut (Net.From (Last)) = Outward
                  and then Cut (Net.To (Last)) /= Outward
                then Big (Net.Capacity (Last)) else 0))
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Cut'First = 1 and then Cut'Last = Net.Num_Nodes
       and then Last <= Net.Num_Arcs,
     Subprogram_Variant => (Decreases => Last);

   --  The nodes of Cut supply more than can leave them, or need more than
   --  can reach them (Theorem_No_Flow).
   function Proves_No_Flow (Net : Network; Cut : Node_Set) return Boolean is
     (Cut_Supply (Net, Cut, Net.Num_Nodes)
        > Cut_Capacity (Net, Cut, True, Net.Num_Arcs)
      or else
      0 - Cut_Supply (Net, Cut, Net.Num_Nodes)
        > Cut_Capacity (Net, Cut, False, Net.Num_Arcs))
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Cut'First = 1 and then Cut'Last = Net.Num_Nodes;

end Optimization.Spec.Flow;
