pragma Ada_2022;
pragma Assertion_Policy (Ghost => Ignore);

package body Optimization.Spec.Flow.Lemmas
  with SPARK_Mode
is
   ------------------------------
   -- Theorem_Least_Assignment --
   ------------------------------

   --  The prices of rows 1 .. Last
   function Row_Sum
     (Row_Price : Price_Vector; Last : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Row_Sum (Row_Price, Last - 1) + Big (Row_Price (Last)))
   with
     Global => null,
     Pre    => Row_Price'First = 1 and then Last <= Row_Price'Last,
     Subprogram_Variant => (Decreases => Last);

   --  The prices of the columns that rows 1 .. Last have
   function Used_Sum
     (Col_Price : Price_Vector; Col_Of : Match_Vector; Last : Natural)
      return Integer_Value
   is
     (if Last = 0 then 0
      else Used_Sum (Col_Price, Col_Of, Last - 1)
             + Big (Col_Price (Col_Of (Last))))
   with
     Global => null,
     Pre    => Col_Price'First = 1 and then Col_Of'First = 1
       and then Last <= Col_Of'Last
       and then (for all I in 1 .. Last => Col_Of (I) in Col_Price'Range),
     Subprogram_Variant => (Decreases => Last);

   function Column_Sum
     (Col_Price : Price_Vector; Last : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Column_Sum (Col_Price, Last - 1) + Big (Col_Price (Last)))
   with
     Global => null,
     Pre    => Col_Price'First = 1 and then Last <= Col_Price'Last,
     Subprogram_Variant => (Decreases => Last);

   function Is_Used
     (Col_Of : Match_Vector; Rows : Natural; J : Positive) return Boolean
   is
     (for some I in 1 .. Rows => Col_Of (I) = J)
   with
     Global => null,
     Pre    => Col_Of'First = 1 and then Rows <= Col_Of'Last;

   --  The prices of the columns 1 .. Last that rows 1 .. Rows do not have
   function Unused_Sum
     (Col_Price : Price_Vector; Col_Of : Match_Vector; Rows, Last : Natural)
      return Integer_Value
   is
     (if Last = 0 then 0
      else Unused_Sum (Col_Price, Col_Of, Rows, Last - 1)
             + (if Is_Used (Col_Of, Rows, Last) then 0
                else Big (Col_Price (Last))))
   with
     Global => null,
     Pre    => Col_Price'First = 1 and then Col_Of'First = 1
       and then Rows <= Col_Of'Last and then Last <= Col_Price'Last,
     Subprogram_Variant => (Decreases => Last);

   --  The next row takes its column out of the unused ones.
   procedure Lemma_Use_Column
     (Col_Price : Price_Vector; Col_Of : Match_Vector; Row : Positive)
   with
     Global => null,
     Pre    => Col_Price'First = 1 and then Col_Of'First = 1
       and then Col_Price'Last in Dimension
       and then Col_Of'Last in Dimension
       and then Row <= Col_Of'Last
       and then Is_Assignment (Col_Of, Col_Price'Last),
     Post   => Unused_Sum (Col_Price, Col_Of, Row, Col_Price'Last)
       = Unused_Sum (Col_Price, Col_Of, Row - 1, Col_Price'Last)
           - Big (Col_Price (Col_Of (Row)))
   is
   begin
      for J in Col_Price'Range loop
         pragma Assert
           (Is_Used (Col_Of, Row, J)
              = (Is_Used (Col_Of, Row - 1, J) or else Col_Of (Row) = J));
         pragma Assert
           (if Col_Of (Row) = J then not Is_Used (Col_Of, Row - 1, J));
         pragma Loop_Invariant
           (Unused_Sum (Col_Price, Col_Of, Row, J)
              = Unused_Sum (Col_Price, Col_Of, Row - 1, J)
                  - (if Col_Of (Row) <= J
                     then Big (Col_Price (Col_Of (Row))) else 0));
      end loop;
   end Lemma_Use_Column;

   --  Used and unused columns together are all columns.
   procedure Lemma_All_Columns
     (Col_Price : Price_Vector; Col_Of : Match_Vector)
   with
     Global => null,
     Pre    => Col_Price'First = 1 and then Col_Of'First = 1
       and then Col_Price'Last in Dimension
       and then Col_Of'Last in Dimension
       and then Is_Assignment (Col_Of, Col_Price'Last),
     Post   => Used_Sum (Col_Price, Col_Of, Col_Of'Last)
         + Unused_Sum (Col_Price, Col_Of, Col_Of'Last, Col_Price'Last)
       = Column_Sum (Col_Price, Col_Price'Last)
   is
   begin
      for J in Col_Price'Range loop
         pragma Loop_Invariant
           (Unused_Sum (Col_Price, Col_Of, 0, J) = Column_Sum (Col_Price, J));
      end loop;
      for Row in Col_Of'Range loop
         Lemma_Use_Column (Col_Price, Col_Of, Row);
         pragma Loop_Invariant
           (Used_Sum (Col_Price, Col_Of, Row)
              + Unused_Sum (Col_Price, Col_Of, Row, Col_Price'Last)
            = Column_Sum (Col_Price, Col_Price'Last));
      end loop;
   end Lemma_All_Columns;

   procedure Theorem_Least_Assignment
     (Cost : Cost_Matrix; Answer : Assignment; Other : Match_Vector)
   is
      Rows : constant Dimension := Answer.Num_Rows;
      Cols : constant Dimension := Answer.Num_Cols;
      U    : Price_Vector renames Answer.Row_Price;
      V    : Price_Vector renames Answer.Col_Price;
   begin
      pragma Assert (Is_Assignment (Answer.Col_Of, Cols));
      Lemma_All_Columns (V, Answer.Col_Of);
      Lemma_All_Columns (V, Other);

      --  Answer pays the prices, and the columns that it leaves cost nothing.
      for I in 1 .. Rows loop
         pragma Loop_Invariant
           (Assignment_Cost (Cost, Answer.Col_Of, I)
              = Row_Sum (U, I) + Used_Sum (V, Answer.Col_Of, I));
      end loop;
      for J in 1 .. Cols loop
         pragma Assert
           (if Answer.Row_Of (J) /= 0
            then Is_Used (Answer.Col_Of, Rows, J));
         pragma Loop_Invariant
           (Unused_Sum (V, Answer.Col_Of, Rows, J) = 0);
      end loop;

      --  Other pays the prices or more, and leaves columns that cost nothing
      --  or less.
      for I in 1 .. Rows loop
         pragma Loop_Invariant
           (Assignment_Cost (Cost, Other, I)
              >= Row_Sum (U, I) + Used_Sum (V, Other, I));
      end loop;
      for J in 1 .. Cols loop
         pragma Loop_Invariant (Unused_Sum (V, Other, Rows, J) <= 0);
      end loop;
   end Theorem_Least_Assignment;

   -------------------
   -- Network flows --
   -------------------

   --  A weight for each node: its price, or whether it belongs to a cut
   type Weight_Vector is array (Positive range <>) of Integer_Value;

   procedure Lemma_Distributes (A, B, Factor : Integer_Value)
   with
     Global => null,
     Post   => Factor * (A + B) = Factor * A + Factor * B
       and then Factor * (A - B) = Factor * A - Factor * B
       and then (A + B) * Factor = A * Factor + B * Factor
       and then (A - B) * Factor = A * Factor - B * Factor;

   procedure Lemma_Distributes (A, B, Factor : Integer_Value) is null;

   --  The net flows out of nodes 1 .. Last along arcs 1 .. Arcs, weighted
   function Node_Sum
     (Net  : Network; Flow : Flow_Vector; W : Weight_Vector;
      Arcs : Natural; Last : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Node_Sum (Net, Flow, W, Arcs, Last - 1)
             + W (Last) * Net_Flow (Net, Flow, Last, Arcs))
   with
     Global => null,
     Pre    => Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then W'First = 1 and then W'Last = Net.Num_Nodes
       and then Arcs <= Net.Num_Arcs and then Last <= Net.Num_Nodes,
     Subprogram_Variant => (Decreases => Last);

   --  The flows along arcs 1 .. Last, weighted with the difference of the
   --  weights of the nodes that each joins
   function Arc_Sum
     (Net  : Network; Flow : Flow_Vector; W : Weight_Vector;
      Last : Natural) return Integer_Value
   is
     (if Last = 0 then 0
      else Arc_Sum (Net, Flow, W, Last - 1)
             + (W (Net.From (Last)) - W (Net.To (Last))) * Big (Flow (Last)))
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then W'First = 1 and then W'Last = Net.Num_Nodes
       and then Last <= Net.Num_Arcs,
     Subprogram_Variant => (Decreases => Last);

   --  One more arc changes the net flow of the two nodes that it joins.
   procedure Lemma_Add_Arc
     (Net : Network; Flow : Flow_Vector; W : Weight_Vector; A : Positive)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then W'First = 1 and then W'Last = Net.Num_Nodes
       and then A <= Net.Num_Arcs,
     Post   => Node_Sum (Net, Flow, W, A, Net.Num_Nodes)
       = Node_Sum (Net, Flow, W, A - 1, Net.Num_Nodes)
           + (W (Net.From (A)) - W (Net.To (A))) * Big (Flow (A))
   is
      F       : constant Integer_Value := Big (Flow (A));
      Out_Of  : constant Integer_Value := W (Net.From (A)) * F;
      Into    : constant Integer_Value := W (Net.To (A)) * F;
      Leaves  : Integer_Value;
      Arrives : Integer_Value;
   begin
      for V in 1 .. Net.Num_Nodes loop
         Leaves := (if Net.From (A) = V then F else 0);
         Arrives := (if Net.To (A) = V then F else 0);
         pragma Assert
           (Net_Flow (Net, Flow, V, A)
              = Net_Flow (Net, Flow, V, A - 1) + Leaves - Arrives);
         Lemma_Distributes
           (Net_Flow (Net, Flow, V, A - 1) + Leaves, Arrives, W (V));
         Lemma_Distributes (Net_Flow (Net, Flow, V, A - 1), Leaves, W (V));
         pragma Assert
           (W (V) * Leaves = (if Net.From (A) = V then Out_Of else 0));
         pragma Assert
           (W (V) * Arrives = (if Net.To (A) = V then Into else 0));
         pragma Assert
           (W (V) * Net_Flow (Net, Flow, V, A)
              = W (V) * Net_Flow (Net, Flow, V, A - 1)
                  + (if Net.From (A) = V then Out_Of else 0)
                  - (if Net.To (A) = V then Into else 0));
         pragma Loop_Invariant
           (Node_Sum (Net, Flow, W, A, V)
              = Node_Sum (Net, Flow, W, A - 1, V)
                  + (if Net.From (A) <= V then Out_Of else 0)
                  - (if Net.To (A) <= V then Into else 0));
      end loop;
      Lemma_Distributes (W (Net.From (A)), W (Net.To (A)), F);
   end Lemma_Add_Arc;

   --  Both orders of summation give the same.
   procedure Lemma_Exchange
     (Net : Network; Flow : Flow_Vector; W : Weight_Vector)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then W'First = 1 and then W'Last = Net.Num_Nodes,
     Post   => Node_Sum (Net, Flow, W, Net.Num_Arcs, Net.Num_Nodes)
       = Arc_Sum (Net, Flow, W, Net.Num_Arcs)
   is
   begin
      for V in 1 .. Net.Num_Nodes loop
         pragma Assert (Net_Flow (Net, Flow, V, 0) = 0);
         pragma Assert (W (V) * Net_Flow (Net, Flow, V, 0) = 0);
         pragma Loop_Invariant (Node_Sum (Net, Flow, W, 0, V) = 0);
      end loop;
      for A in 1 .. Net.Num_Arcs loop
         Lemma_Add_Arc (Net, Flow, W, A);
         pragma Loop_Invariant
           (Node_Sum (Net, Flow, W, A, Net.Num_Nodes)
              = Arc_Sum (Net, Flow, W, A));
      end loop;
   end Lemma_Exchange;

   --  Two flows have the same sum over the arcs: it depends on the supplies
   --  only.
   procedure Lemma_Same_Sum
     (Net : Network; One, Two : Flow_Vector; W : Weight_Vector)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Is_Flow (Net, One) and then Is_Flow (Net, Two)
       and then W'First = 1 and then W'Last = Net.Num_Nodes,
     Post   => Arc_Sum (Net, One, W, Net.Num_Arcs)
       = Arc_Sum (Net, Two, W, Net.Num_Arcs)
   is
   begin
      Lemma_Exchange (Net, One, W);
      Lemma_Exchange (Net, Two, W);
      for V in 1 .. Net.Num_Nodes loop
         pragma Assert
           (Net_Flow (Net, One, V, Net.Num_Arcs) = Big (Net.Supply (V)));
         pragma Assert
           (Net_Flow (Net, Two, V, Net.Num_Arcs) = Big (Net.Supply (V)));
         pragma Loop_Invariant
           (Node_Sum (Net, One, W, Net.Num_Arcs, V)
              = Node_Sum (Net, Two, W, Net.Num_Arcs, V));
      end loop;
   end Lemma_Same_Sum;

   --  Factor has the sign of the difference.
   procedure Lemma_Product_Rises (Factor, From, To : Integer_Value)
   with
     Global => null,
     Pre    => (if To > From then Factor >= 0)
       and then (if To < From then Factor <= 0),
     Post   => Factor * From <= Factor * To;

   procedure Lemma_Product_Rises (Factor, From, To : Integer_Value) is
   begin
      Lemma_Distributes (To, From, Factor);
      if To > From then
         pragma Assert (Factor * (To - From) >= 0);
      elsif To < From then
         pragma Assert (Factor * (To - From) >= 0);
      end if;
   end Lemma_Product_Rises;

   procedure Theorem_Least_Flow
     (Net : Network; Answer : Flow_Solution; Other : Flow_Vector)
   is
      M : constant Dimension := Net.Num_Arcs;
      W : constant Weight_Vector (1 .. Net.Num_Nodes) :=
        [for V in 1 .. Net.Num_Nodes => Big (Answer.Potential (V))];
      Before, After : Integer_Value;
      Cost, Fall    : Integer_Value;
   begin
      Lemma_Same_Sum (Net, Answer.Flow, Other, W);
      for A in 1 .. M loop
         Before := Big (Answer.Flow (A));
         After := Big (Other (A));
         Cost := Big (Net.Cost (A));
         Fall := W (Net.From (A)) - W (Net.To (A));
         pragma Assert
           (Big (Spec.Flow.Reduced_Cost (Net, Answer.Potential, A))
              = Cost + Fall);
         Lemma_Product_Rises (Cost + Fall, Before, After);
         Lemma_Distributes (Cost, Fall, Before);
         Lemma_Distributes (Cost, Fall, After);
         pragma Loop_Invariant
           (Flow_Cost (Net, Answer.Flow, A)
              + Arc_Sum (Net, Answer.Flow, W, A)
            <= Flow_Cost (Net, Other, A) + Arc_Sum (Net, Other, W, A));
      end loop;
   end Theorem_Least_Flow;

   procedure Theorem_No_Flow
     (Net : Network; Cut : Node_Set; Other : Flow_Vector)
   is
      M : constant Dimension := Net.Num_Arcs;
      W : constant Weight_Vector (1 .. Net.Num_Nodes) :=
        [for V in 1 .. Net.Num_Nodes => (if Cut (V) then 1 else 0)];
      F : Integer_Value;
   begin
      if not Is_Flow (Net, Other) then
         return;
      end if;
      Lemma_Exchange (Net, Other, W);
      for V in 1 .. Net.Num_Nodes loop
         pragma Loop_Invariant
           (Node_Sum (Net, Other, W, M, V) = Cut_Supply (Net, Cut, V));
      end loop;
      for A in 1 .. M loop
         F := (W (Net.From (A)) - W (Net.To (A))) * Big (Other (A));
         pragma Assert
           (F = (if Cut (Net.From (A)) = Cut (Net.To (A)) then 0
                 elsif Cut (Net.From (A)) then Big (Other (A))
                 else 0 - Big (Other (A))));
         pragma Loop_Invariant
           (Arc_Sum (Net, Other, W, A) <= Cut_Capacity (Net, Cut, True, A));
         pragma Loop_Invariant
           (0 - Arc_Sum (Net, Other, W, A)
              <= Cut_Capacity (Net, Cut, False, A));
      end loop;
      pragma Assert (not Is_Flow (Net, Other));
   end Theorem_No_Flow;

end Optimization.Spec.Flow.Lemmas;
