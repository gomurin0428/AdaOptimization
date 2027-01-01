pragma Ada_2022;

package body Optimization.Flow
  with SPARK_Mode
is
   use Optimization.Spec.Flow;

   --------------------
   -- Counting zeros --
   --------------------

   --  Free columns are zeros of Row_Of, and columns outside the tree zeros of
   --  Rank: their number says that there is a next column to go to.
   function Zeros (V : Match_Vector; Last : Natural) return Natural is
     (if Last = 0 then 0
      else Zeros (V, Last - 1) + (if V (Last) = 0 then 1 else 0))
   with
     Ghost,
     Global => null,
     Pre    => V'First = 1 and then Last <= V'Last,
     Post   => Zeros'Result <= Last,
     Subprogram_Variant => (Decreases => Last);

   function Has_Zero (V : Match_Vector) return Boolean is
     (for some J in V'Range => V (J) = 0)
   with Ghost, Global => null;

   --  Lemmas about these numbers. They never run, unlike the functions
   --  above, which the run-time checks of contracts call.
   package Counting is
      pragma Assertion_Policy (Ghost => Ignore);

      procedure Lemma_Zero_Exists (V : Match_Vector)
      with
        Ghost,
        Global => null,
        Pre    => V'First = 1 and then V'Last in Dimension,
        Post   => Has_Zero (V) = (Zeros (V, V'Last) > 0);

      --  After differs from Before in one element, which was zero.
      procedure Lemma_Fill_Zero
        (Before, After : Match_Vector; At_J : Positive)
      with
        Ghost,
        Global => null,
        Pre    => Before'First = 1 and then After'First = 1
          and then Before'Last = After'Last
          and then At_J <= Before'Last
          and then Before (At_J) = 0 and then After (At_J) /= 0
          and then (for all K in Before'Range =>
                      (if K /= At_J then (Before (K) = 0) = (After (K) = 0))),
        Post   => Zeros (After, After'Last) = Zeros (Before, Before'Last) - 1;

      procedure Lemma_All_Zero (V : Match_Vector)
      with
        Ghost,
        Global => null,
        Pre    => V'First = 1 and then V'Last in Dimension
          and then (for all J in V'Range => V (J) = 0),
        Post   => Zeros (V, V'Last) = V'Last;
   end Counting;

   package body Counting is
      pragma Assertion_Policy (Ghost => Ignore);

      procedure Lemma_Zero_Exists (V : Match_Vector) is
      begin
         for J in V'Range loop
            pragma Loop_Invariant
              ((for some K in 1 .. J => V (K) = 0) = (Zeros (V, J) > 0));
         end loop;
      end Lemma_Zero_Exists;

      procedure Lemma_Fill_Zero
        (Before, After : Match_Vector; At_J : Positive) is
      begin
         for J in Before'Range loop
            pragma Loop_Invariant
              (Zeros (After, J)
                 = Zeros (Before, J) - (if At_J <= J then 1 else 0));
         end loop;
      end Lemma_Fill_Zero;

      procedure Lemma_All_Zero (V : Match_Vector) is
      begin
         for J in V'Range loop
            pragma Loop_Invariant (Zeros (V, J) = J);
         end loop;
      end Lemma_All_Zero;
   end Counting;
   use Counting;

   ----------------------
   -- Solve_Assignment --
   ----------------------

   --  Rows are added one by one. The tree of a new row Added holds the
   --  columns that it reaches at the least cost above the prices: it goes to
   --  a column, from there to the row that has this column, and on. It grows
   --  until it reaches a free column; then the rows along the path to that
   --  column each move on to the next column of the path.

   function Are_In_Range
     (Row_Price : Price_Vector; Last : Natural) return Boolean
   is
     (for all I in 1 .. Last => Row_Price (I) in -Max_Cost .. Max_Cost)
   with
     Ghost,
     Global => null,
     Pre    => Row_Price'First = 1 and then Last <= Row_Price'Last;

   --  The row that the tree reaches with column J
   function Row_At
     (Row_Of : Match_Vector; Added : Positive; J : Natural) return Natural
   is
     (if J = 0 then Added else Row_Of (J))
   with
     Ghost,
     Global => null,
     Pre    => J = 0 or else J in Row_Of'Range;

   function In_Tree
     (Col_Of, Rank : Match_Vector; Added, I : Positive) return Boolean
   is
     (I = Added or else Rank (Col_Of (I)) /= 0)
   with
     Global => null,
     Pre    => I in Col_Of'Range
       and then (if I /= Added then Col_Of (I) in Rank'Range);

   function Same_Columns
     (Cost                      : Cost_Matrix;
      Col_Of, Row_Of            : Match_Vector;
      Row_Price, Col_Price      : Price_Vector;
      Slack                     : Slack_Vector;
      Way, Rank                 : Match_Vector;
      Added                     : Positive) return Boolean
   is
     (Cost'First (1) = 1 and then Cost'First (2) = 1
      and then Cost'Last (2) <= Max_Dimension
      and then Added <= Cost'Last (1)
      and then Cost'Last (1) <= Cost'Last (2)
      and then Col_Of'First = 1 and then Col_Of'Last = Cost'Last (1)
      and then Row_Price'First = 1 and then Row_Price'Last = Cost'Last (1)
      and then Row_Of'First = 1 and then Row_Of'Last = Cost'Last (2)
      and then Col_Price'First = 1 and then Col_Price'Last = Cost'Last (2)
      and then Slack'First = 1 and then Slack'Last = Cost'Last (2)
      and then Way'First = 1 and then Way'Last = Cost'Last (2)
      and then Rank'First = 1 and then Rank'Last = Cost'Last (2))
   with Ghost, Global => null;

   --  The links of the tree lead back to the new row, by falling rank.
   function Is_Linked (Row_Of, Way, Rank : Match_Vector) return Boolean is
     (for all J in Rank'Range =>
        (Way (J) = 0
         or else (Way (J) in Rank'Range and then Rank (Way (J)) /= 0))
        and then
        (if Rank (J) /= 0
         then Row_Of (J) /= 0
           and then (Way (J) = 0 or else Rank (Way (J)) < Rank (J))))
   with
     Ghost,
     Global => null,
     Pre    => Row_Of'First = Rank'First and then Row_Of'Last = Rank'Last
       and then Way'First = Rank'First and then Way'Last = Rank'Last;

   --  Slack is what the edge into each column leaves above the prices: zero
   --  in the tree, and nowhere more than any edge from the tree leaves.
   function Is_Slack
     (Cost                      : Cost_Matrix;
      Col_Of, Row_Of            : Match_Vector;
      Row_Price, Col_Price      : Price_Vector;
      Slack                     : Slack_Vector;
      Way, Rank                 : Match_Vector;
      Added                     : Positive) return Boolean
   is
     ((for all J in Rank'Range =>
         Row_Price (Row_At (Row_Of, Added, Way (J))) + Col_Price (J)
             + Slack (J)
           = Cost (Row_At (Row_Of, Added, Way (J)), J)
         and then (if Rank (J) /= 0 then Slack (J) = 0))
      and then
      (for all I in 1 .. Added =>
         (if In_Tree (Col_Of, Rank, Added, I)
          then (for all J in Rank'Range =>
                  Row_Price (I) + Col_Price (J) + Slack (J)
                    <= Cost (I, J)))))
   with
     Ghost,
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Are_Matched (Col_Of, Row_Of, Added - 1)
       and then Is_Linked (Row_Of, Way, Rank);

   --  What holds of the matching and the prices while a row is added
   function Is_Growing
     (Cost                      : Cost_Matrix;
      Col_Of, Row_Of            : Match_Vector;
      Row_Price, Col_Price      : Price_Vector;
      Slack                     : Slack_Vector;
      Way, Rank                 : Match_Vector;
      Added                     : Positive) return Boolean
   is
     (Are_Matched (Col_Of, Row_Of, Added - 1)
      and then Has_Zero (Row_Of)
      and then Never_Exceed (Cost, Row_Price, Col_Price, Added)
      and then Are_Paid (Cost, Col_Of, Row_Price, Col_Price, Added - 1)
      and then Free_At_Zero (Row_Of, Col_Price)
      and then Are_In_Range (Row_Price, Added)
      and then Is_Linked (Row_Of, Way, Rank)
      and then Is_Slack
                 (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way,
                  Rank, Added))
   with
     Ghost,
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added);

   --  The new row gets the highest price that no column refuses, and a tree
   --  without columns.
   procedure Start_Tree
     (Cost              : Cost_Matrix;
      Col_Of, Row_Of    : Match_Vector;
      Row_Price         : in out Price_Vector;
      Col_Price         : Price_Vector;
      Slack             : in out Slack_Vector;
      Way, Rank         : in out Match_Vector;
      Added             : Positive)
   with
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Are_Matched (Col_Of, Row_Of, Added - 1)
       and then Has_Zero (Row_Of)
       and then Never_Exceed (Cost, Row_Price, Col_Price, Added - 1)
       and then Are_Paid (Cost, Col_Of, Row_Price, Col_Price, Added - 1)
       and then Free_At_Zero (Row_Of, Col_Price),
     Post   =>
       Is_Growing
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then (for all J in Rank'Range => Rank (J) = 0)
   is
      Best : Int64 := Cost (Added, 1) - Col_Price (1);
   begin
      for J in Col_Price'Range loop
         Best := Int64'Min (Best, Cost (Added, J) - Col_Price (J));
         pragma Loop_Invariant (Best in -Max_Cost .. 3 * Max_Cost);
         pragma Loop_Invariant
           (for all K in 1 .. J => Best + Col_Price (K) <= Cost (Added, K));
      end loop;
      Row_Price (Added) := Best;
      for J in Rank'Range loop
         Slack (J) := Cost (Added, J) - Best - Col_Price (J);
         Way (J) := 0;
         Rank (J) := 0;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Way (K) = 0 and then Rank (K) = 0
              and then Best + Col_Price (K) + Slack (K) = Cost (Added, K));
      end loop;
   end Start_Tree;

   --  The prices of the rows of the tree rise and those of its columns fall
   --  by Amount, which no edge out of the tree refuses.
   procedure Shift_Prices
     (Cost                 : Cost_Matrix;
      Col_Of, Row_Of       : Match_Vector;
      Row_Price, Col_Price : in out Price_Vector;
      Slack                : in out Slack_Vector;
      Way, Rank            : Match_Vector;
      Added                : Positive;
      Amount               : Slack_Value)
   with
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Is_Growing
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then (for all J in Rank'Range =>
                   (if Rank (J) = 0 then Amount <= Slack (J))),
     Post   =>
       Is_Growing
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then (for all J in Rank'Range =>
                   (if Rank (J) = 0
                    then Slack (J) = Slack'Old (J) - Amount))
   is
   begin
      for I in 1 .. Added loop
         if In_Tree (Col_Of, Rank, Added, I) then
            Row_Price (I) := Row_Price (I) + Amount;
         end if;
         pragma Loop_Invariant
           (for all K in Row_Price'Range =>
              Row_Price (K) = Row_Price'Loop_Entry (K)
                + (if K <= I and then In_Tree (Col_Of, Rank, Added, K)
                   then Amount else 0));
      end loop;
      for J in Rank'Range loop
         if Rank (J) /= 0 then
            Col_Price (J) := Col_Price (J) - Amount;
         else
            Slack (J) := Slack (J) - Amount;
         end if;
         pragma Loop_Invariant
           (for all K in Rank'Range =>
              Col_Price (K) = Col_Price'Loop_Entry (K)
                - (if K <= J and then Rank (K) /= 0 then Amount else 0));
         pragma Loop_Invariant
           (for all K in Rank'Range =>
              Slack (K) = Slack'Loop_Entry (K)
                - (if K <= J and then Rank (K) = 0 then Amount else 0));
      end loop;
   end Shift_Prices;

   --  Column Next joins the tree, and with it the row that has it.
   procedure Extend_Tree
     (Cost                 : Cost_Matrix;
      Col_Of, Row_Of       : Match_Vector;
      Row_Price, Col_Price : Price_Vector;
      Slack                : in out Slack_Vector;
      Way, Rank            : in out Match_Vector;
      Added                : Positive;
      Next                 : Positive;
      Count                : Index)
   with
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Is_Growing
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Next in Rank'Range
       and then Rank (Next) = 0 and then Slack (Next) = 0
       and then Row_Of (Next) /= 0
       and then (for all J in Rank'Range => Rank (J) < Count),
     Post   =>
       Is_Growing
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Rank = (Rank'Old with delta Next => Count)
   is
      I   : constant Index := Row_Of (Next);
      Gap : Int64;
   begin
      Rank (Next) := Count;
      for J in Rank'Range loop
         if Rank (J) = 0 then
            Gap := Cost (I, J) - Row_Price (I) - Col_Price (J);
            if Gap < Slack (J) then
               Slack (J) := Gap;
               Way (J) := Next;
            end if;
         end if;
         pragma Loop_Invariant
           (for all K in Rank'Range =>
              (if Rank (K) /= 0 or else K > J
               then Slack (K) = Slack'Loop_Entry (K)
                 and then Way (K) = Way'Loop_Entry (K)));
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              (if Rank (K) = 0
               then Slack (K) <= Slack'Loop_Entry (K)
                 and then Row_Price (I) + Col_Price (K) + Slack (K)
                            <= Cost (I, K)
                 and then
                 (if Way (K) = Next
                  then Row_Price (I) + Col_Price (K) + Slack (K)
                         = Cost (I, K)
                  else Way (K) = Way'Loop_Entry (K)
                    and then Slack (K) = Slack'Loop_Entry (K))));
      end loop;
   end Extend_Tree;

   --  Column Last, which is free, gets the row at the other end of its edge;
   --  that row's old column gets the row before it, and so on up to the new
   --  row.
   procedure Augment
     (Cost                 : Cost_Matrix;
      Col_Of, Row_Of       : in out Match_Vector;
      Row_Price, Col_Price : Price_Vector;
      Slack                : Slack_Vector;
      Way, Rank            : Match_Vector;
      Added                : Positive;
      Last                 : Positive)
   with
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Is_Growing
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Last in Row_Of'Range
       and then Row_Of (Last) = 0 and then Slack (Last) = 0,
     Post   =>
       Are_Matched (Col_Of, Row_Of, Added)
       and then Are_Paid (Cost, Col_Of, Row_Price, Col_Price, Added)
       and then Free_At_Zero (Row_Of, Col_Price)
       and then Row_Of (Last) /= 0
       and then (for all J in Row_Of'Range =>
                   (if J /= Last
                    then (Row_Of (J) = 0) = (Row_Of'Old (J) = 0)))
   is
      J : Index := Last;
      P : Dimension;
      I : Index;
   begin
      loop
         P := Way (J);
         exit when P = 0;
         I := Row_Of (P);
         Row_Of (J) := I;
         Col_Of (I) := J;
         J := P;
         pragma Loop_Invariant (J in Rank'Range and then Rank (J) /= 0);
         --  J is the column that its row has just left.
         pragma Loop_Invariant
           (for all K in 1 .. Added - 1 => Col_Of (K) /= J);
         pragma Loop_Invariant
           (for all K in Rank'Range =>
              (if Rank (K) /= 0 and then Rank (K) <= Rank (J)
               then Row_Of (K) = Row_Of'Loop_Entry (K)));
         pragma Loop_Invariant
           (for all K in 1 .. Added - 1 => Row_Of (Col_Of (K)) = K);
         pragma Loop_Invariant
           (for all K in Row_Of'Range =>
              Row_Of (K) <= Added - 1
              and then
                (if K /= J and then Row_Of (K) /= 0
                 then Col_Of (Row_Of (K)) = K)
              and then
                (if K = Last then Row_Of (K) /= 0
                 else (Row_Of (K) = 0) = (Row_Of'Loop_Entry (K) = 0)));
         pragma Loop_Invariant
           (Are_Paid (Cost, Col_Of, Row_Price, Col_Price, Added - 1));
         pragma Loop_Variant (Decreases => Rank (J));
      end loop;
      Row_Of (J) := Added;
      Col_Of (Added) := J;
   end Augment;

   --  One more row
   procedure Add_Row
     (Cost                 : Cost_Matrix;
      Col_Of, Row_Of       : in out Match_Vector;
      Row_Price, Col_Price : in out Price_Vector;
      Slack                : in out Slack_Vector;
      Way, Rank            : in out Match_Vector;
      Added                : Positive)
   with
     Global => null,
     Pre    =>
       Same_Columns
         (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
          Added)
       and then Zeros (Row_Of, Row_Of'Last) = Row_Of'Last - (Added - 1)
       and then Are_Matched (Col_Of, Row_Of, Added - 1)
       and then Never_Exceed (Cost, Row_Price, Col_Price, Added - 1)
       and then Are_Paid (Cost, Col_Of, Row_Price, Col_Price, Added - 1)
       and then Free_At_Zero (Row_Of, Col_Price),
     Post   =>
       Zeros (Row_Of, Row_Of'Last) = Row_Of'Last - Added
       and then Are_Matched (Col_Of, Row_Of, Added)
       and then Never_Exceed (Cost, Row_Price, Col_Price, Added)
       and then Are_Paid (Cost, Col_Of, Row_Price, Col_Price, Added)
       and then Free_At_Zero (Row_Of, Col_Price)
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Loop_Variant => Ignore,
         Assert => Ignore);
      Row_Before  : constant Match_Vector := Row_Of with Ghost;
      Rank_Before : Match_Vector := Rank with Ghost;
      Count       : Dimension := 0;
      Next        : Dimension;
   begin
      Lemma_Zero_Exists (Row_Of);
      Start_Tree
        (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
         Added);
      Lemma_All_Zero (Rank);
      loop
         pragma Loop_Invariant
           (Is_Growing
              (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
               Added));
         pragma Loop_Invariant
           (for all J in Rank'Range => Rank (J) <= Count);
         pragma Loop_Invariant (Zeros (Rank, Rank'Last) = Rank'Last - Count);
         pragma Loop_Variant (Increases => Count);

         --  The nearest column outside the tree
         Lemma_Zero_Exists (Rank);
         Next := 0;
         for J in Rank'Range loop
            if Rank (J) = 0
              and then (Next = 0 or else Slack (J) < Slack (Next))
            then
               Next := J;
            end if;
            pragma Loop_Invariant (Next <= J);
            pragma Loop_Invariant (if Next /= 0 then Rank (Next) = 0);
            pragma Loop_Invariant
              (for all K in 1 .. J =>
                 (if Rank (K) = 0
                  then Next /= 0 and then Slack (Next) <= Slack (K)));
         end loop;
         Shift_Prices
           (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
            Added, Slack (Next));
         exit when Row_Of (Next) = 0;

         Rank_Before := Rank;
         Count := Count + 1;
         Extend_Tree
           (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank,
            Added, Next, Count);
         Lemma_Fill_Zero (Rank_Before, Rank, Next);
      end loop;
      Augment
        (Cost, Col_Of, Row_Of, Row_Price, Col_Price, Slack, Way, Rank, Added,
         Next);
      Lemma_Fill_Zero (Row_Before, Row_Of, Next);
   end Add_Row;

   procedure Solve_Assignment
     (Cost   : Cost_Matrix;
      Work   : out Assignment_Workspace;
      Answer : out Assignment)
   is
      pragma Assertion_Policy
        (Ghost => Ignore, Loop_Invariant => Ignore, Assert => Ignore);
   begin
      --  Part by part: an aggregate of this size could need memory of its
      --  own.
      Work.Slack := [others => 0];
      Work.Way := [others => 0];
      Work.Rank := [others => 0];
      Answer.Col_Of := [others => 0];
      Answer.Row_Of := [others => 0];
      Answer.Row_Price := [others => 0];
      Answer.Col_Price := [others => 0];
      Answer.Total := 0;
      Lemma_All_Zero (Answer.Row_Of);
      for I in 1 .. Answer.Num_Rows loop
         pragma Loop_Invariant
           (Zeros (Answer.Row_Of, Answer.Num_Cols)
              = Answer.Num_Cols - (I - 1));
         pragma Loop_Invariant
           (Are_Matched (Answer.Col_Of, Answer.Row_Of, I - 1));
         pragma Loop_Invariant
           (Never_Exceed
              (Cost, Answer.Row_Price, Answer.Col_Price, I - 1));
         pragma Loop_Invariant
           (Are_Paid
              (Cost, Answer.Col_Of, Answer.Row_Price, Answer.Col_Price,
               I - 1));
         pragma Loop_Invariant
           (Free_At_Zero (Answer.Row_Of, Answer.Col_Price));
         Add_Row
           (Cost, Answer.Col_Of, Answer.Row_Of, Answer.Row_Price,
            Answer.Col_Price, Work.Slack, Work.Way, Work.Rank, I);
      end loop;
      for I in 1 .. Answer.Num_Rows loop
         Answer.Total := Answer.Total + Cost (I, Answer.Col_Of (I));
         pragma Loop_Invariant
           (abs Answer.Total <= Int64 (I) * Max_Cost);
         pragma Loop_Invariant
           (Big (Answer.Total) = Assignment_Cost (Cost, Answer.Col_Of, I));
      end loop;
   end Solve_Assignment;

   --------------------------
   -- The checks of a flow --
   --------------------------

   --  What the flow leaves of each supply
   procedure Get_Balance
     (Net     : Network;
      Flow    : Flow_Vector;
      Balance : in out Potential_Vector)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Balance'First = 1 and then Balance'Last = Net.Num_Nodes,
     Post   => (for all V in Balance'Range =>
                  Big (Balance (V))
                    = Big (Net.Supply (V))
                        - Net_Flow (Net, Flow, V, Net.Num_Arcs))
   is
   begin
      for V in Balance'Range loop
         Balance (V) := Net.Supply (V);
         pragma Loop_Invariant
           (for all K in 1 .. V => Balance (K) = Net.Supply (K));
      end loop;
      for A in 1 .. Net.Num_Arcs loop
         Balance (Net.From (A)) := Balance (Net.From (A)) - Flow (A);
         Balance (Net.To (A)) := Balance (Net.To (A)) + Flow (A);
         pragma Loop_Invariant
           (for all V in Balance'Range =>
              abs Balance (V) <= (Int64 (A) + 1) * Max_Flow);
         pragma Loop_Invariant
           (for all V in Balance'Range =>
              Big (Balance (V))
                = Big (Net.Supply (V)) - Net_Flow (Net, Flow, V, A));
      end loop;
   end Get_Balance;

   --  The cost of the flow, if that and every sum on the way to it is at most
   --  Cost_Limit in size
   Cost_Limit : constant := 4 * 10 ** 18;

   procedure Get_Total
     (Net   : Network;
      Flow  : Flow_Vector;
      Total : out Int64;
      Fits  : out Boolean)
   with
     Global => null,
     Pre    => Flow'First = 1 and then Flow'Last = Net.Num_Arcs,
     Post   =>
       (if Fits then Big (Total) = Flow_Cost (Net, Flow, Net.Num_Arcs))
   is
      Sum   : Int64 range -Cost_Limit .. Cost_Limit := 0;
      Added : Int64;
   begin
      Total := 0;
      Fits := False;
      for A in 1 .. Net.Num_Arcs loop
         if Flow (A) > 0 then
            if abs Net.Cost (A) > Cost_Limit / Flow (A) then
               return;
            end if;
            Added := Net.Cost (A) * Flow (A);
            if abs (Sum + Added) > Cost_Limit then
               return;
            end if;
            Sum := Sum + Added;
         end if;
         pragma Loop_Invariant (Big (Sum) = Flow_Cost (Net, Flow, A));
      end loop;
      Total := Sum;
      Fits := True;
   end Get_Total;

   function Is_Complementary
     (Net : Network; Flow : Flow_Vector; Potential : Potential_Vector)
      return Boolean
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Potential'First = 1 and then Potential'Last = Net.Num_Nodes,
     Post   => Is_Complementary'Result
       = Are_Complementary (Net, Flow, Potential)
   is
      Gain : Int64;
   begin
      for A in 1 .. Net.Num_Arcs loop
         Gain := Net.Cost (A)
           + (Potential (Net.From (A)) - Potential (Net.To (A)));
         if (Flow (A) < Net.Capacity (A) and then Gain < 0)
           or else (Flow (A) > 0 and then Gain > 0)
         then
            return False;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. A =>
              (if Flow (K) < Net.Capacity (K)
               then Reduced_Cost (Net, Potential, K) >= 0)
              and then
              (if Flow (K) > 0
               then Reduced_Cost (Net, Potential, K) <= 0));
      end loop;
      return True;
   end Is_Complementary;

   function Is_Blocking (Net : Network; Cut : Node_Set) return Boolean
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Cut'First = 1 and then Cut'Last = Net.Num_Nodes,
     Post   => Is_Blocking'Result = Proves_No_Flow (Net, Cut)
   is
      Supply, Leaving, Arriving : Int64 := 0;
   begin
      for V in 1 .. Net.Num_Nodes loop
         if Cut (V) then
            Supply := Supply + Net.Supply (V);
         end if;
         pragma Loop_Invariant (abs Supply <= Int64 (V) * Max_Flow);
         pragma Loop_Invariant (Big (Supply) = Cut_Supply (Net, Cut, V));
      end loop;
      for A in 1 .. Net.Num_Arcs loop
         if Cut (Net.From (A)) and then not Cut (Net.To (A)) then
            Leaving := Leaving + Net.Capacity (A);
         elsif Cut (Net.To (A)) and then not Cut (Net.From (A)) then
            Arriving := Arriving + Net.Capacity (A);
         end if;
         pragma Loop_Invariant (Leaving in 0 .. Int64 (A) * Max_Flow);
         pragma Loop_Invariant (Arriving in 0 .. Int64 (A) * Max_Flow);
         pragma Loop_Invariant
           (Big (Leaving) = Cut_Capacity (Net, Cut, True, A));
         pragma Loop_Invariant
           (Big (Arriving) = Cut_Capacity (Net, Cut, False, A));
      end loop;
      return Supply > Leaving or else -Supply > Arriving;
   end Is_Blocking;

   --  Optimal_Verified: Answer.Flow and Answer.Potential are optimal, and
   --  cost Total. Invalid_Model: the cost is too large.
   procedure Check_Least
     (Net     : Network;
      Answer  : Flow_Solution;
      Balance : in out Potential_Vector;
      Total   : out Int64;
      Status  : out Solve_Status)
   with
     Global => null,
     Pre    => Is_Valid (Net) and then Same_Shape (Net, Answer)
       and then Balance'First = 1 and then Balance'Last = Net.Num_Nodes,
     Post   => Status in Optimal_Verified | Invalid_Model
                         | Numerical_Difficulties
       and then
       (if Status = Optimal_Verified
        then Is_Flow (Net, Answer.Flow)
          and then Are_Complementary (Net, Answer.Flow, Answer.Potential)
          and then
            Big (Total) = Flow_Cost (Net, Answer.Flow, Net.Num_Arcs))
   is
      Fits : Boolean;
   begin
      Get_Total (Net, Answer.Flow, Total, Fits);
      Status := (if Fits then Numerical_Difficulties else Invalid_Model);
      if not Fits
        or else not Is_Complementary (Net, Answer.Flow, Answer.Potential)
      then
         return;
      end if;
      for A in 1 .. Net.Num_Arcs loop
         if Answer.Flow (A) > Net.Capacity (A) then
            return;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. A => Answer.Flow (K) <= Net.Capacity (K));
      end loop;
      Get_Balance (Net, Answer.Flow, Balance);
      for V in 1 .. Net.Num_Nodes loop
         if Balance (V) /= 0 then
            return;
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. V =>
              Net_Flow (Net, Answer.Flow, K, Net.Num_Arcs)
                = Big (Net.Supply (K)));
      end loop;
      Status := Optimal_Verified;
   end Check_Least;

   ---------------------------
   -- The search for a flow --
   ---------------------------

   --  The search has no other claim to being right than the checks above:
   --  what is proved of it is that it ends and stays within its arrays. The
   --  numbers are limited to the range of Potential_Value, which no network
   --  of a valid size makes it reach.

   Unreached : constant Potential_Value := Potential_Value'Last;

   function Clamp (X : Int64) return Potential_Value is
     (Int64'Max
        (Potential_Value'First, Int64'Min (Potential_Value'Last, X)))
   with Global => null;

   function Are_Linked (Work : Flow_Workspace) return Boolean is
     ((for all V in 1 .. Work.Num_Nodes =>
         Work.First_Out (V) <= Work.Num_Arcs
         and then Work.First_In (V) <= Work.Num_Arcs)
      and then
      (for all A in 1 .. Work.Num_Arcs =>
         Work.Next_Out (A) < A and then Work.Next_In (A) < A)
      and then
      (for all V in 1 .. Work.Num_Nodes => Work.Arc (V) <= Work.Num_Arcs))
   with Ghost, Global => null;

   procedure Clear (Work : out Flow_Workspace)
   with
     Global => null,
     Post   => Are_Linked (Work) and then not Work.Is_Stopped
   is
   begin
      Work.First_Out := [others => 0];
      Work.First_In := [others => 0];
      Work.Next_Out := [others => 0];
      Work.Next_In := [others => 0];
      Work.Excess := [others => 0];
      Work.Distance := [others => 0];
      Work.Arc := [others => 0];
      Work.Backward := [others => False];
      Work.Settled := [others => False];
      Work.Is_Stopped := False;
      Work.Flow := [others => 0];
      Work.Potential := [others => 0];
   end Clear;

   procedure Link_Arcs (Net : Network; Work : in out Flow_Workspace)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Are_Linked (Work),
     Post   => Are_Linked (Work)
   is
   begin
      Work.First_Out := [others => 0];
      Work.First_In := [others => 0];
      for A in 1 .. Net.Num_Arcs loop
         Work.Next_Out (A) := Work.First_Out (Net.From (A));
         Work.First_Out (Net.From (A)) := A;
         Work.Next_In (A) := Work.First_In (Net.To (A));
         Work.First_In (Net.To (A)) := A;
         pragma Loop_Invariant
           (for all V in 1 .. Net.Num_Nodes =>
              Work.First_Out (V) <= A and then Work.First_In (V) <= A);
         pragma Loop_Invariant
           (for all K in 1 .. Net.Num_Arcs =>
              Work.Next_Out (K) < K and then Work.Next_In (K) < K);
      end loop;
   end Link_Arcs;

   --  A way to node V over arc A, for Extra above the prices
   procedure Offer
     (Work     : in out Flow_Workspace;
      V        : Index;
      A        : Index;
      Backward : Boolean;
      From     : Potential_Value;
      Extra    : Int64)
   with
     Global => null,
     Pre    => V <= Work.Num_Nodes and then A <= Work.Num_Arcs
       and then Are_Linked (Work),
     Post   => Are_Linked (Work)
   is
      Length : constant Potential_Value := Clamp (From + Clamp (Extra));
   begin
      if not Work.Settled (V) and then Length < Work.Distance (V) then
         Work.Distance (V) := Length;
         Work.Arc (V) := A;
         Work.Backward (V) := Backward;
      end if;
   end Offer;

   --  Settles the nodes in the order of their distance from the nodes with an
   --  excess (Dijkstra), up to the first one that needs something: Target, or
   --  0 if no such node can be reached
   procedure Find_Target
     (Net       : Network;
      Flow      : Flow_Vector;
      Potential : Potential_Vector;
      Work      : in out Flow_Workspace;
      Target    : out Dimension)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Potential'First = 1 and then Potential'Last = Net.Num_Nodes
       and then Are_Linked (Work),
     Post   => Target <= Net.Num_Nodes and then Are_Linked (Work)
   is
      Near, A : Dimension;
   begin
      --  The nodes with an excess still have no arc: no way to one of them has
      --  ever been shorter than none.
      for V in 1 .. Net.Num_Nodes loop
         Work.Distance (V) := (if Work.Excess (V) > 0 then 0 else Unreached);
         Work.Settled (V) := False;
      end loop;
      Target := 0;
      for Step in 1 .. Net.Num_Nodes loop
         pragma Loop_Invariant (Are_Linked (Work));
         Near := 0;
         for V in 1 .. Net.Num_Nodes loop
            if not Work.Settled (V)
              and then Work.Distance (V) < Unreached
              and then (Near = 0
                        or else Work.Distance (V) < Work.Distance (Near))
            then
               Near := V;
            end if;
            pragma Loop_Invariant (Near <= V);
         end loop;
         exit when Near = 0;
         Work.Settled (Near) := True;
         if Work.Excess (Near) < 0 then
            Target := Near;
            exit;
         end if;

         A := Work.First_Out (Near);
         while A /= 0 loop
            pragma Loop_Invariant (A <= Net.Num_Arcs);
            pragma Loop_Invariant (Are_Linked (Work));
            pragma Loop_Variant (Decreases => A);
            if Flow (A) < Net.Capacity (A) then
               Offer
                 (Work, Net.To (A), A, False, Work.Distance (Near),
                  Net.Cost (A)
                    + (Potential (Near) - Potential (Net.To (A))));
            end if;
            A := Work.Next_Out (A);
         end loop;

         A := Work.First_In (Near);
         while A /= 0 loop
            pragma Loop_Invariant (A <= Net.Num_Arcs);
            pragma Loop_Invariant (Are_Linked (Work));
            pragma Loop_Variant (Decreases => A);
            if Flow (A) > 0 then
               Offer
                 (Work, Net.From (A), A, True, Work.Distance (Near),
                  -Net.Cost (A)
                    + (Potential (Near) - Potential (Net.From (A))));
            end if;
            A := Work.Next_In (A);
         end loop;
      end loop;
   end Find_Target;

   --  The prices rise so that no arc on the way to Target costs more than
   --  they allow, and none is worth more than its cost.
   procedure Raise_Prices
     (Potential : in out Potential_Vector;
      Work      : Flow_Workspace;
      Target    : Index)
   with
     Global => null,
     Pre    => Potential'Last = Work.Num_Nodes
       and then Target <= Work.Num_Nodes
   is
   begin
      for V in Potential'Range loop
         Potential (V) := Clamp
           (Potential (V)
              + Int64'Min (Work.Distance (V), Work.Distance (Target)));
      end loop;
   end Raise_Prices;

   --  Sends as much as it can take along the path to Target.
   procedure Send
     (Net    : Network;
      Flow   : in out Flow_Vector;
      Work   : in out Flow_Workspace;
      Target : Index)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Flow'First = 1 and then Flow'Last = Net.Num_Arcs
       and then Target <= Net.Num_Nodes
       and then Are_Linked (Work),
     Post   => Are_Linked (Work)
   is
      Amount : Flow_Value :=
        Int64'Max (0, Int64'Min (Max_Flow, -Work.Excess (Target)));
      V      : Index := Target;
      A      : Dimension;
   begin
      --  A path has fewer arcs than there are nodes.
      for Step in 1 .. Net.Num_Nodes loop
         pragma Loop_Invariant (V <= Net.Num_Nodes);
         A := Work.Arc (V);
         exit when A = 0;
         if Work.Backward (V) then
            Amount := Int64'Min (Amount, Flow (A));
            V := Net.To (A);
         else
            Amount := Int64'Min
              (Amount, Int64'Max (0, Net.Capacity (A) - Flow (A)));
            V := Net.From (A);
         end if;
      end loop;
      Amount := Int64'Max (0, Int64'Min (Amount, Work.Excess (V)));
      Work.Excess (V) := Clamp (Work.Excess (V) - Amount);
      Work.Excess (Target) := Clamp (Work.Excess (Target) + Amount);

      V := Target;
      for Step in 1 .. Net.Num_Nodes loop
         pragma Loop_Invariant (V <= Net.Num_Nodes);
         A := Work.Arc (V);
         exit when A = 0;
         if Work.Backward (V) then
            Flow (A) := Int64'Max (0, Flow (A) - Amount);
            V := Net.To (A);
         else
            Flow (A) := Int64'Min (Max_Flow, Flow (A) + Amount);
            V := Net.From (A);
         end if;
      end loop;
   end Send;

   --  An answer without a flow. Total is still zero.
   procedure Give_Up (Answer : in out Flow_Solution; Status : Solve_Status)
   with
     Global => null,
     Post   => Answer.Status = Status
       and then Answer.Iterations = Answer.Iterations'Old
   is
   begin
      Answer.Status := Status;
      Answer.Flow := [others => 0];
      Answer.Potential := [others => 0];
   end Give_Up;

   --  Finds one path after another, from the flow and the prices in Answer on,
   --  until there is none left or the limit ends the call.
   procedure Go_On
     (Net               : Network;
      Work              : in out Flow_Workspace;
      Answer            : in out Flow_Solution;
      Max_Augmentations : Natural)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Work.Num_Nodes = Net.Num_Nodes
       and then Work.Num_Arcs = Net.Num_Arcs
       and then Same_Shape (Net, Answer)
       and then Answer.Iterations = 0
       and then Are_Linked (Work),
     Post   => Answer.Iterations <= Max_Augmentations
       and then Is_Proved (Net, Answer)
       and then Work.Is_Stopped = (Answer.Status = Iteration_Limit)
   is
      Target : Dimension;
      Total  : Int64;
      Status : Solve_Status;
      Sends  : Boolean := False;
      Needs  : Boolean := False;
   begin
      Get_Balance (Net, Answer.Flow, Work.Excess);
      loop
         pragma Loop_Invariant (Are_Linked (Work));
         pragma Loop_Invariant (Answer.Iterations <= Max_Augmentations);
         pragma Loop_Variant (Increases => Answer.Iterations);
         Find_Target (Net, Answer.Flow, Answer.Potential, Work, Target);
         exit when Target = 0;
         if Answer.Iterations = Max_Augmentations then
            Work.Is_Stopped := True;
            Work.Flow := Answer.Flow;
            Work.Potential := Answer.Potential;
            Give_Up (Answer, Iteration_Limit);
            return;
         end if;
         Answer.Iterations := Answer.Iterations + 1;
         Raise_Prices (Answer.Potential, Work, Target);
         Send (Net, Answer.Flow, Work, Target);
      end loop;

      Work.Is_Stopped := False;
      for V in 1 .. Net.Num_Nodes loop
         Sends := Sends or else Work.Excess (V) > 0;
         Needs := Needs or else Work.Excess (V) < 0;
      end loop;
      if Sends or else Needs then
         --  What the search has reached is full of supplies, and every arc
         --  out of it is full. If nothing is left to send, the nodes need
         --  more than they supply together.
         Give_Up (Answer, Numerical_Difficulties);
         for V in 1 .. Net.Num_Nodes loop
            Answer.Cut (V) := not Sends or else Work.Settled (V);
         end loop;
         if Is_Blocking (Net, Answer.Cut) then
            Answer.Status := Infeasible_Verified;
         end if;
      else
         Check_Least (Net, Answer, Work.Excess, Total, Status);
         if Status = Optimal_Verified then
            Answer.Status := Optimal_Verified;
            Answer.Total := Total;
         else
            Give_Up (Answer, Status);
         end if;
      end if;
   end Go_On;

   procedure Solve
     (Net               : Network;
      Work              : out Flow_Workspace;
      Answer            : out Flow_Solution;
      Max_Augmentations : Natural := 1_000_000)
   is
   begin
      Clear (Work);
      Answer.Status := Invalid_Model;
      Answer.Iterations := 0;
      Answer.Flow := [others => 0];
      Answer.Potential := [others => 0];
      Answer.Total := 0;
      Answer.Cut := [others => False];
      if not Is_Valid (Net) then
         return;
      end if;
      Link_Arcs (Net, Work);

      --  With prices of zero, every arc is worth using if it costs less than
      --  nothing, and no other one is.
      for A in 1 .. Net.Num_Arcs loop
         if Net.Cost (A) < 0 then
            Answer.Flow (A) := Net.Capacity (A);
         end if;
      end loop;
      Go_On (Net, Work, Answer, Max_Augmentations);
   end Solve;

   procedure Continue
     (Net               : Network;
      Work              : in out Flow_Workspace;
      Answer            : out Flow_Solution;
      Max_Augmentations : Natural := 1_000_000)
   is
   begin
      if Work.Is_Stopped and then Is_Valid (Net) then
         Answer.Status := Invalid_Model;
         Answer.Iterations := 0;
         Answer.Flow := Work.Flow;
         Answer.Potential := Work.Potential;
         Answer.Total := 0;
         Answer.Cut := [others => False];
         Clear (Work);
         Link_Arcs (Net, Work);
         Go_On (Net, Work, Answer, Max_Augmentations);
      else
         Solve (Net, Work, Answer, Max_Augmentations);
      end if;
   end Continue;

   procedure Verify
     (Net      : Network;
      Answer   : Flow_Solution;
      Work     : out Flow_Workspace;
      Verified : out Boolean)
   is
      Total  : Int64;
      Status : Solve_Status;
   begin
      Clear (Work);
      Verified := False;
      if not Is_Valid (Net) then
         return;
      end if;
      if Answer.Status = Optimal_Verified then
         Check_Least (Net, Answer, Work.Excess, Total, Status);
         Verified := Status = Optimal_Verified and then Total = Answer.Total;
      elsif Answer.Status = Infeasible_Verified then
         Verified := Is_Blocking (Net, Answer.Cut);
      end if;
   end Verify;

   --------------------
   -- Transportation --
   --------------------

   --  The arcs of source I, which follow those of the sources before it
   procedure Set_Routes
     (Cost           : Cost_Matrix;
      Supply, Demand : Flow_Vector;
      I              : Index;
      Net            : in out Network)
   with
     Global => null,
     Pre    => Cost'First (1) = 1 and then Cost'First (2) = 1
       and then Supply'First = 1 and then Demand'First = 1
       and then Cost'Last (1) in Dimension and then Cost'Last (2) in Dimension
       and then Supply'Last = Cost'Last (1)
       and then Demand'Last = Cost'Last (2)
       and then Is_Size (Supply'Last, Demand'Last)
       and then Net.Num_Nodes = Num_Nodes (Supply'Last, Demand'Last)
       and then Net.Num_Arcs = Num_Arcs (Supply'Last, Demand'Last)
       and then I <= Supply'Last
       and then Is_Valid (Net),
     Post   => Is_Valid (Net)
       and then
       (for all V in 1 .. Net.Num_Nodes =>
          Net.Supply (V) = Net.Supply'Old (V))
       and then
       (for all A in 1 .. (I - 1) * (Demand'Last + 1) =>
          Net.From (A) = Net.From'Old (A)
          and then Net.To (A) = Net.To'Old (A)
          and then Net.Capacity (A) = Net.Capacity'Old (A)
          and then Net.Cost (A) = Net.Cost'Old (A))
       and then
       (for all J in 1 .. Demand'Last + 1 =>
          Is_Route
            (Cost, Supply, Demand, Net, I, J,
             Route (Supply'Last, Demand'Last, I, J)))
   is
      Width : constant Index := Demand'Last + 1;
      Start : constant Dimension := (I - 1) * Width;
   begin
      for J in 1 .. Width loop
         Net.From (Start + J) := I;
         Net.To (Start + J) := Supply'Last + J;
         if J < Width then
            Net.Cost (Start + J) := Cost (I, J);
            Net.Capacity (Start + J) := Int64'Min (Supply (I), Demand (J));
         else
            Net.Cost (Start + J) := 0;
            Net.Capacity (Start + J) := Supply (I);
         end if;
         pragma Loop_Invariant (Is_Valid (Net));
         pragma Loop_Invariant
           (for all A in 1 .. Start =>
              Net.From (A) = Net.From'Loop_Entry (A)
              and then Net.To (A) = Net.To'Loop_Entry (A)
              and then Net.Capacity (A) = Net.Capacity'Loop_Entry (A)
              and then Net.Cost (A) = Net.Cost'Loop_Entry (A));
         pragma Loop_Invariant
           (for all L in 1 .. J =>
              Is_Route (Cost, Supply, Demand, Net, I, L, Start + L));
      end loop;
   end Set_Routes;

   procedure Set_Transportation
     (Cost           : Cost_Matrix;
      Supply, Demand : Flow_Vector;
      Net            : out Network;
      Good           : out Boolean)
   is
      Sources : constant Index := Supply'Last;
      Offered : Int64 := 0;
      Wanted  : Int64 := 0;
   begin
      Net.Supply := [others => 0];
      Net.From := [others => 1];
      Net.To := [others => 1];
      Net.Capacity := [others => 0];
      Net.Cost := [others => 0];
      for I in Supply'Range loop
         Offered := Offered + Supply (I);
         Net.Supply (I) := Supply (I);
         pragma Loop_Invariant (Offered in 0 .. Int64 (I) * Max_Flow);
         pragma Loop_Invariant (Big (Offered) = Total_Of (Supply, I));
         pragma Loop_Invariant
           (for all K in 1 .. I => Net.Supply (K) = Supply (K));
      end loop;
      for J in Demand'Range loop
         Wanted := Wanted + Demand (J);
         Net.Supply (Sources + J) := -Demand (J);
         pragma Loop_Invariant (Wanted in 0 .. Int64 (J) * Max_Flow);
         pragma Loop_Invariant (Big (Wanted) = Total_Of (Demand, J));
         pragma Loop_Invariant
           (for all K in Supply'Range => Net.Supply (K) = Supply (K));
         pragma Loop_Invariant
           (for all K in 1 .. J => Net.Supply (Sources + K) = -Demand (K));
      end loop;
      Good := Offered <= Max_Flow and then Wanted <= Max_Flow;
      if Good then
         Net.Supply (Net.Num_Nodes) := Wanted - Offered;
      end if;

      for I in Supply'Range loop
         Set_Routes (Cost, Supply, Demand, I, Net);
         pragma Loop_Invariant (Is_Valid (Net));
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              (for all L in 1 .. Demand'Last + 1 =>
                 Route (Supply'Last, Demand'Last, K, L)
                   <= I * (Demand'Last + 1)
                 and then
                 Is_Route
                   (Cost, Supply, Demand, Net, K, L,
                    Route (Supply'Last, Demand'Last, K, L))));
         pragma Loop_Invariant
           (for all V in 1 .. Net.Num_Nodes =>
              Net.Supply (V) = Net.Supply'Loop_Entry (V));
      end loop;
   end Set_Transportation;

end Optimization.Flow;
