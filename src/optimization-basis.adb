pragma Ada_2022;

package body Optimization.Basis
  with SPARK_Mode
is
   --  Most of the time of the simplex method is spent in loops over the
   --  entries of A and of its factors. In the record F, the place of an array
   --  depends on the sizes of the problem, and the compiler would compute it
   --  anew for every entry. So these loops are in local procedures that get F
   --  and the vectors with sizes that are constants.

   --  Entries of the factors up to this size are rounding errors.
   Tiny : constant := 1.0E-14;

   --  A pivot has at least this share of the largest entry of its column. A
   --  column without an entry of Least_Pivot depends on those before it.
   Share       : constant := 0.1;
   Least_Pivot : constant := 1.0E-7;

   procedure Load (Model : Dense_Problem; F : in out Factors) is
      Size : Dimension;
   begin
      F.Col_Size := [others => 0];
      for I in 1 .. F.Num_Rows loop
         Size := 0;
         for J in 1 .. F.Num_Vars loop
            if Model.A (I, J) /= 0.0 then
               Size := Size + 1;
               F.Row_Col (I, Size) := J;
               F.Col_Size (J) := F.Col_Size (J) + 1;
               F.Col_Row (J, F.Col_Size (J)) := I;
            end if;
            pragma Loop_Invariant (Size <= J);
            pragma Loop_Invariant
              (for all K in 1 .. F.Num_Vars =>
                 F.Col_Size (K) <= (if K <= J then I else I - 1));
         end loop;
         F.Row_Size (I) := Size;
         pragma Loop_Invariant
           (for all K in 1 .. F.Num_Vars => F.Col_Size (K) <= I);
      end loop;
   end Load;

   procedure Load_Values (Model : Dense_Problem; F : in out Factors) is
   begin
      for I in 1 .. F.Num_Rows loop
         for E in 1 .. Row_Length (F, I) loop
            F.Row_Value (I, E) :=
              Scaled (Model, F, I, Col_Of (F, F.Row_Col (I, E)));
         end loop;
      end loop;
   end Load_Values;

   -------------
   -- Factors --
   -------------

   --  How many steps the factors have, how many multiples step K takes, and
   --  the same for the updates; as in Row_Of, held to the size of the arrays

   function Steps (F : Factors) return Dimension is
     (Dimension'Min (F.Num_Pivots, F.Num_Rows))
   with
     Global => null,
     Post   => Steps'Result <= F.Num_Rows;

   function Low_Length (F : Factors; K : Index) return Dimension is
     (Dimension'Min (F.Low_End (K), F.Num_Rows))
   with
     Global => null,
     Pre    => K <= F.Num_Rows,
     Post   => Low_Length'Result <= F.Num_Rows;

   function Updates (F : Factors) return Dimension is
     (Dimension'Min (F.Num_Updates, Max_Updates))
   with
     Global => null,
     Post   => Updates'Result <= Max_Updates;

   function Update_Length (F : Factors; K : Index) return Dimension is
     (Dimension'Min (F.Update_Size (K), F.Num_Rows))
   with
     Global => null,
     Pre    => K <= Max_Updates,
     Post   => Update_Length'Result <= F.Num_Rows;

   function Eta_Length (F : Factors; K : Index) return Dimension is
     (Dimension'Min (F.Eta_Size (K), F.Num_Rows))
   with
     Global => null,
     Pre    => K <= Max_Updates,
     Post   => Eta_Length'Result <= F.Num_Rows;

   --  The entries of column J of A, in Part, and their rows, in Listed (1 ..
   --  Size)
   procedure List_Column
     (Model : Dense_Problem; F : in out Factors; J : Index;
      Size  : out Dimension)
   with
     Global => null,
     Pre    => Same_Size (Model, F) and then J <= F.Num_Vars,
     Post   => Size <= F.Num_Rows
   is
      I : Index;
   begin
      Size := Col_Length (F, J);
      for E in 1 .. Size loop
         I := Row_Of (F, F.Col_Row (J, E));
         F.Listed (E) := I;
         F.Is_Listed (I) := True;
         F.Part (I) := Scaled (Model, F, I, J);
      end loop;
   end List_Column;

   procedure Clear_List (F : in out Factors; Size : Dimension)
   with
     Global => null,
     Pre    => Size <= F.Num_Rows
   is
      I : Index;
   begin
      for E in 1 .. Size loop
         I := Row_Of (F, F.Listed (E));
         F.Is_Listed (I) := False;
         F.Part (I) := 0.0;
      end loop;
   end Clear_List;

   --  Takes from the listed column what the steps from First on take.
   procedure Eliminate
     (F : in out Factors; First : Positive; Size : in out Dimension)
   with
     Global => null,
     Pre    => Size <= F.Num_Rows,
     Post   => Size <= F.Num_Rows
   is
      Factor : Number;
      I      : Index;
   begin
      for K in First .. Steps (F) loop
         Factor := F.Part (Row_Of (F, F.Pivot_Row (K)));
         if Factor /= 0.0 then
            for E in 1 .. Low_Length (F, K) loop
               I := Row_Of (F, F.Line_Row (K, E));
               if not F.Is_Listed (I) and then Size < F.Num_Rows then
                  F.Is_Listed (I) := True;
                  Size := Size + 1;
                  F.Listed (Size) := I;
               end if;
               F.Part (I) :=
                 Plus_Product (F.Part (I), -Factor, F.Line_Value (K, E));
               pragma Loop_Invariant (Size <= F.Num_Rows);
            end loop;
         end if;
         pragma Loop_Invariant (Size <= F.Num_Rows);
      end loop;
   end Eliminate;

   --  The size of the largest entry of the listed column in an open row
   function Largest_Open (F : Factors; Size : Dimension) return Number
   with
     Global => null,
     Pre    => Size <= F.Num_Rows,
     Post   => Largest_Open'Result >= 0.0
   is
      Largest : Number := 0.0;
      I       : Index;
   begin
      for E in 1 .. Size loop
         I := Row_Of (F, F.Listed (E));
         if F.Is_Open (I) then
            Largest := Long_Float'Max (Largest, abs F.Part (I));
         end if;
         pragma Loop_Invariant (Largest >= 0.0);
      end loop;
      return Largest;
   end Largest_Open;

   --  The open row with the fewest entries among those whose entry in the
   --  listed column is large enough; 0 if there is none
   procedure Choose_Row
     (F : Factors; Size : Dimension; R : out Dimension)
   with
     Global => null,
     Pre    => Size <= F.Num_Rows,
     Post   => R <= F.Num_Rows
   is
      Largest : constant Number := Largest_Open (F, Size);
      I       : Index;
   begin
      R := 0;
      if Largest < Least_Pivot then
         return;
      end if;
      for E in 1 .. Size loop
         I := Row_Of (F, F.Listed (E));
         if F.Is_Open (I) and then abs F.Part (I) >= Share * Largest
           and then
             (R = 0 or else F.Row_Count (I) < F.Row_Count (R)
              or else (F.Row_Count (I) = F.Row_Count (R)
                       and then abs F.Part (I) > abs F.Part (R)))
         then
            R := I;
         end if;
         pragma Loop_Invariant (R <= F.Num_Rows);
      end loop;
   end Choose_Row;

   --  Eliminates the listed column J with row R.
   procedure Take_Pivot
     (F : in out Factors; R, J : Index; Size : Dimension)
   with
     Global => null,
     Pre    => F.Num_Pivots < F.Num_Rows and then Size <= F.Num_Rows
       and then R <= F.Num_Rows and then J <= F.Num_Vars
   is
      Value : constant Number := F.Part (R);
      K     : constant Index := F.Num_Pivots + 1;
      Last  : Dimension := 0;
      I     : Index;
   begin
      F.Num_Pivots := K;
      F.Order (K) := J;
      F.Pivot_Row (K) := R;
      F.Pivot (K) := Value;
      F.Is_Open (R) := False;
      F.Waits (J) := False;
      for E in 1 .. Size loop
         I := Row_Of (F, F.Listed (E));
         if F.Is_Open (I) and then abs F.Part (I) > Tiny then
            Last := Last + 1;
            F.Line_Row (K, Last) := I;
            F.Line_Value (K, Last) := Ratio (F.Part (I), Value);
         end if;
         pragma Loop_Invariant (Last <= E);
      end loop;
      F.Low_End (K) := Last;
      for E in 1 .. Size loop
         exit when Last = F.Num_Rows;
         I := Row_Of (F, F.Listed (E));
         if I /= R and then not F.Is_Open (I) and then abs F.Part (I) > Tiny
         then
            Last := Last + 1;
            F.Line_Row (K, Last) := I;
            F.Line_Value (K, Last) := F.Part (I);
         end if;
         pragma Loop_Invariant (Last <= F.Num_Rows);
      end loop;
      F.Line_End (K) := Last;
   end Take_Pivot;

   --  The step for the slack of row I, which is in the basis
   procedure Take_Slack (F : in out Factors; I : Index)
   with
     Global => null,
     Pre    => I <= F.Num_Rows
   is
      K : Index;
   begin
      if F.Num_Pivots < F.Num_Rows then
         K := F.Num_Pivots + 1;
         F.Num_Pivots := K;
         F.Order (K) := F.Num_Vars + I;
         F.Pivot_Row (K) := I;
         F.Pivot (K) := 1.0;
         F.Low_End (K) := 0;
         F.Line_End (K) := 0;
         F.Is_Open (I) := False;
      end if;
   end Take_Slack;

   --  Which rows are open, which columns wait, and how many entries they have
   --  in each other
   procedure Count_Entries
     (F         : in out Factors;
      Col_Place : Place_Vector;
      Row_Place : Place_Vector)
   with
     Global => null,
     Pre    => Col_Place'First = 1 and then Col_Place'Last = F.Num_Vars
       and then Row_Place'First = 1 and then Row_Place'Last = F.Num_Rows
   is
      Count : Dimension;
      I     : Index;
   begin
      for I in 1 .. F.Num_Rows loop
         F.Is_Open (I) := Row_Place (I) /= Basic;
         F.Row_Count (I) := 0;
      end loop;
      for J in 1 .. F.Num_Vars loop
         F.Waits (J) := Col_Place (J) = Basic;
         Count := 0;
         if F.Waits (J) then
            for E in 1 .. Col_Length (F, J) loop
               I := Row_Of (F, F.Col_Row (J, E));
               if F.Is_Open (I) and then F.Row_Count (I) < F.Num_Vars then
                  Count := Count + 1;
                  F.Row_Count (I) := F.Row_Count (I) + 1;
               end if;
               pragma Loop_Invariant (Count <= E);
            end loop;
         end if;
         F.Col_Count (J) := Count;
      end loop;
   end Count_Entries;

   --  Columns with one open row leave no multiples behind.
   procedure Take_Single_Columns (Model : Dense_Problem; F : in out Factors)
   with
     Global => null,
     Pre    => Same_Size (Model, F)
   is
      Top     : Dimension := 0;
      Size, R : Dimension;
      J, Next : Index;
   begin
      for J in 1 .. F.Num_Vars loop
         if F.Waits (J) and then F.Col_Count (J) = 1 then
            Top := Top + 1;
            F.Next_Col (Top) := J;
         end if;
         pragma Loop_Invariant (Top <= J);
      end loop;
      for Step in 1 .. F.Num_Vars loop
         exit when Top = 0;
         J := Col_Of (F, F.Next_Col (Top));
         Top := Top - 1;
         if F.Waits (J) and then F.Col_Count (J) = 1 then
            List_Column (Model, F, J, Size);
            Choose_Row (F, Size, R);
            if R /= 0 and then F.Num_Pivots < F.Num_Rows then
               Take_Pivot (F, R, J, Size);
               for E in 1 .. Row_Length (F, R) loop
                  Next := Col_Of (F, F.Row_Col (R, E));
                  if F.Waits (Next) and then F.Col_Count (Next) > 0 then
                     F.Col_Count (Next) := F.Col_Count (Next) - 1;
                     if F.Col_Count (Next) = 1 and then Top < F.Num_Vars then
                        Top := Top + 1;
                        F.Next_Col (Top) := Next;
                     end if;
                  end if;
                  pragma Loop_Invariant (Top <= F.Num_Vars);
               end loop;
            end if;
            Clear_List (F, Size);
         end if;
         pragma Loop_Invariant (Top <= F.Num_Vars);
      end loop;
   end Take_Single_Columns;

   --  The first column that waits and has an entry in row R; 0 if there is
   --  none
   function Waiting_In (F : Factors; R : Index) return Dimension
   with
     Global => null,
     Pre    => R <= F.Num_Rows,
     Post   => Waiting_In'Result <= F.Num_Vars
   is
      J : Index;
   begin
      for E in 1 .. Row_Length (F, R) loop
         J := Col_Of (F, F.Row_Col (R, E));
         if F.Waits (J) then
            return J;
         end if;
      end loop;
      return 0;
   end Waiting_In;

   --  A row with an entry in one column only: the multiples that its step
   --  takes are zero for the columns after it. List: memory for the rows
   procedure Take_Single_Rows
     (Model : Dense_Problem;
      F     : in out Factors;
      List  : in out Variable_Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, F)
       and then List'First = 1 and then List'Last = F.Num_Rows
   is
      Top     : Dimension := 0;
      Size, J : Dimension;
      R, Next : Index;
   begin
      for I in 1 .. F.Num_Rows loop
         if F.Is_Open (I) and then F.Row_Count (I) = 1 then
            Top := Top + 1;
            List (Top) := I;
         end if;
         pragma Loop_Invariant (Top <= I);
      end loop;
      for Step in 1 .. F.Num_Rows loop
         exit when Top = 0;
         R := Variable'Min (List (Top), F.Num_Rows);
         Top := Top - 1;
         J := (if F.Is_Open (R) and then F.Row_Count (R) = 1
               then Waiting_In (F, R) else 0);
         if J /= 0 then
            List_Column (Model, F, J, Size);
            if abs F.Part (R)
                 >= Long_Float'Max
                      (Least_Pivot, Share * Largest_Open (F, Size))
              and then F.Num_Pivots < F.Num_Rows
            then
               Take_Pivot (F, R, J, Size);
               for E in 1 .. Size loop
                  Next := Row_Of (F, F.Listed (E));
                  if F.Is_Open (Next) and then F.Row_Count (Next) > 0 then
                     F.Row_Count (Next) := F.Row_Count (Next) - 1;
                     if F.Row_Count (Next) = 1 and then Top < F.Num_Rows then
                        Top := Top + 1;
                        List (Top) := Next;
                     end if;
                  end if;
                  pragma Loop_Invariant (Top <= F.Num_Rows);
               end loop;
            end if;
            Clear_List (F, Size);
         end if;
         pragma Loop_Invariant (Top <= F.Num_Rows);
      end loop;
   end Take_Single_Rows;

   --  The columns that are left, those with few entries first
   procedure Take_Rest
     (Model     : Dense_Problem;
      F         : in out Factors;
      Col_Place : in out Place_Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, F)
       and then Col_Place'First = 1 and then Col_Place'Last = F.Num_Vars
   is
      First   : constant Positive := F.Num_Pivots + 1;
      Bound   : Dimension := 2;
      Least   : Dimension;
      Size, R : Dimension;
   begin
      --  Every round takes at least one column, if one is left.
      for Round in 1 .. F.Num_Vars + 1 loop
         Least := Dimension'Last;
         for J in 1 .. F.Num_Vars loop
            if F.Waits (J) then
               if F.Col_Count (J) <= Bound then
                  List_Column (Model, F, J, Size);
                  Eliminate (F, First, Size);
                  Choose_Row (F, Size, R);
                  if R /= 0 and then F.Num_Pivots < F.Num_Rows then
                     Take_Pivot (F, R, J, Size);
                  else
                     F.Waits (J) := False;
                     Col_Place (J) := At_Lower;
                  end if;
                  Clear_List (F, Size);
               else
                  Least := Dimension'Min (Least, F.Col_Count (J));
               end if;
            end if;
         end loop;
         exit when Least = Dimension'Last;
         Bound := Dimension'Max
           (Least, Integer'Min (Dimension'Last, Bound + Bound / 4));
      end loop;
   end Take_Rest;

   --  Sets Has_Rows, Back_Low and Back_End, and copies the entries.
   procedure Copy_By_Rows (F : in out Factors)
   with
     Global => null,
     Pre    => F.Num_Rows > 0
   is
      M : constant Index := F.Num_Rows;
      N : constant Index := F.Num_Vars;
      subtype Sized_Factors is Factors (N, M);

      --  Copies the first part of each line (Is_Low) or the second one. Fits:
      --  there was room for all entries.
      procedure Copy
        (F : in out Sized_Factors; Is_Low : Boolean; Fits : out Boolean)
      with Inline_Always
      is
         Low_End, Size : Dimension;
         Line          : Index;
      begin
         Fits := True;
         for K in 1 .. M loop
            Low_End := Dimension'Min (F.Low_End (K), M);
            for E in (if Is_Low then 1 else Low_End + 1)
              .. (if Is_Low then Low_End
                  else Dimension'Min (F.Line_End (K), M))
            loop
               Line := Positive'Min
                 (F.Step_At (Index'Min (F.Line_Row (K, E), M)), M);
               Size := F.Back_End (Line);
               if Size >= M - Dimension'Min (F.Line_End (Line), M) then
                  Fits := False;
                  return;
               end if;
               F.Line_Row (Line, M - Size) := F.Pivot_Row (K);
               F.Line_Value (Line, M - Size) := F.Line_Value (K, E);
               F.Back_End (Line) := Size + 1;
            end loop;
         end loop;
      end Copy;

      Fits : Boolean;
   begin
      F.Back_End := [others => 0];
      Copy (F, Is_Low => True, Fits => Fits);
      F.Back_Low := F.Back_End;
      if Fits then
         Copy (F, Is_Low => False, Fits => Fits);
      end if;
      F.Has_Rows := Fits;
   end Copy_By_Rows;

   procedure Factorize
     (Model     : Dense_Problem;
      F         : in out Factors;
      Col_Place : in out Place_Vector;
      Row_Place : in out Place_Vector;
      B_Var     : in out Variable_Vector)
   is
      R : Index;
   begin
      F.Num_Pivots := 0;
      F.Num_Updates := 0;
      Count_Entries (F, Col_Place, Row_Place);
      for I in 1 .. F.Num_Rows loop
         if not F.Is_Open (I) then
            Take_Slack (F, I);
         end if;
      end loop;
      F.Num_Slacks := F.Num_Pivots;
      Take_Single_Columns (Model, F);
      F.First_Low := F.Num_Pivots + 1;
      Take_Single_Rows (Model, F, B_Var);
      Take_Rest (Model, F, Col_Place);
      for I in 1 .. F.Num_Rows loop
         if F.Is_Open (I) then
            Row_Place (I) := Basic;
            Take_Slack (F, I);
         end if;
      end loop;
      for K in 1 .. Steps (F) loop
         R := Row_Of (F, F.Pivot_Row (K));
         B_Var (R) := F.Order (K);
         F.Step_At (R) := K;
      end loop;
      if F.Num_Rows > 0 then
         Copy_By_Rows (F);
      end if;
   end Factorize;

   ---------------
   -- Solutions --
   ---------------

   --  A row whose step became the last one may still have entries in the lists
   --  of the columns that now come before it. They do not count any more: the
   --  value of such a row waits here while the other steps use its place.
   type Update_Values is array (1 .. Max_Updates) of Number;

   --  Takes from Y what the lower factor and the updates take from a column.
   procedure Solve_Lower (F : Factors; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => F.Num_Rows > 0
       and then Y'First = 1 and then Y'Last = F.Num_Rows
   is
      M : constant Index := F.Num_Rows;
      N : constant Index := F.Num_Vars;
      subtype Sized_Factors is Factors (N, M);
      subtype Column is Number_Vector (1 .. M);

      procedure Run (F : Sized_Factors; Y : in out Column)
      with Inline_Always
      is
         Factor : Number;
         I, R   : Index;
      begin
         for K in F.First_Low .. M loop
            Factor := Y (Index'Min (F.Pivot_Row (K), M));
            if Factor /= 0.0 then
               for E in 1 .. Dimension'Min (F.Low_End (K), M) loop
                  I := Index'Min (F.Line_Row (K, E), M);
                  Y (I) := Plus_Product (Y (I), -Factor, F.Line_Value (K, E));
               end loop;
            end if;
         end loop;
         for K in 1 .. Updates (F) loop
            R := Index'Min (F.Update_At (K), M);
            Factor := Y (R);
            for E in 1 .. Dimension'Min (F.Eta_Size (K), M) loop
               I := Index'Min (F.Eta_Row (K, E), M);
               Factor := Plus_Product (Factor, Y (I), F.Eta_Value (K, E));
            end loop;
            Y (R) := Factor;
         end loop;
      end Run;
   begin
      Run (F, Y);
   end Solve_Lower;

   --  Solves the equations with the upper factor for Y.
   procedure Solve_Upper (F : Factors; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => F.Num_Rows > 0
       and then Y'First = 1 and then Y'Last = F.Num_Rows
   is
      M : constant Index := F.Num_Rows;
      N : constant Index := F.Num_Vars;
      subtype Sized_Factors is Factors (N, M);
      subtype Column is Number_Vector (1 .. M);

      procedure Run (F : Sized_Factors; Y : in out Column)
      with Inline_Always
      is
         Value  : Update_Values := [others => 0.0];
         Factor : Number;
         I, R   : Index;
      begin
         for K in reverse 1 .. Updates (F) loop
            R := Index'Min (F.Update_At (K), M);
            if Y (R) /= 0.0 and then F.Step_At (R) = M + K then
               Factor := Ratio (Y (R), F.Update_Pivot (K));
               Value (K) := Factor;
               for E in 1 .. Dimension'Min (F.Update_Size (K), M) loop
                  I := Index'Min (F.Update_Row (K, E), M);
                  Y (I) := Plus_Product
                    (Y (I), -Factor, F.Update_Value (K, E));
               end loop;
            end if;
         end loop;
         for K in reverse F.Num_Slacks + 1 .. M loop
            R := Index'Min (F.Pivot_Row (K), M);
            if Y (R) /= 0.0 and then F.Step_At (R) = K then
               Factor := Ratio (Y (R), F.Pivot (K));
               Y (R) := Factor;
               for E in Dimension'Min (F.Low_End (K), M) + 1
                 .. Dimension'Min (F.Line_End (K), M)
               loop
                  I := Index'Min (F.Line_Row (K, E), M);
                  Y (I) := Plus_Product (Y (I), -Factor, F.Line_Value (K, E));
               end loop;
            end if;
         end loop;
         for K in 1 .. Updates (F) loop
            R := Index'Min (F.Update_At (K), M);
            if F.Step_At (R) = M + K then
               Y (R) := Value (K);
            end if;
         end loop;
      end Run;
   begin
      Run (F, Y);
   end Solve_Upper;

   --  The same for the transposed factor. Y is zero in the rows of the steps
   --  before First. With the entries by rows, only the rows with a value that
   --  is not zero take part.
   procedure Solve_Upper_Transposed
     (F : Factors; First : Positive; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => F.Num_Rows > 0
       and then Y'First = 1 and then Y'Last = F.Num_Rows
   is
      M : constant Index := F.Num_Rows;
      N : constant Index := F.Num_Vars;
      subtype Sized_Factors is Factors (N, M);
      subtype Column is Number_Vector (1 .. M);

      procedure Run (F : Sized_Factors; Y : in out Column)
      with Inline_Always
      is
         Value  : Update_Values := [others => 0.0];
         Factor : Number;
         I, R   : Index;
      begin
         for K in 1 .. Updates (F) loop
            R := Index'Min (F.Update_At (K), M);
            if F.Step_At (R) = M + K then
               Value (K) := Y (R);
               Y (R) := 0.0;
            end if;
         end loop;
         if F.Has_Rows then
            for K in First .. M loop
               R := Index'Min (F.Pivot_Row (K), M);
               if Y (R) /= 0.0 and then F.Step_At (R) = K then
                  Factor := Ratio (Y (R), F.Pivot (K));
                  Y (R) := Factor;
                  for E in M + 1 - Dimension'Min (F.Back_End (K), M)
                    .. M - Dimension'Min (F.Back_Low (K), M)
                  loop
                     I := Index'Min (F.Line_Row (K, E), M);
                     Y (I) := Plus_Product
                       (Y (I), -Factor, F.Line_Value (K, E));
                  end loop;
               end if;
            end loop;
         else
            for K in First .. M loop
               R := Index'Min (F.Pivot_Row (K), M);
               if F.Step_At (R) = K then
                  Factor := Y (R);
                  for E in Dimension'Min (F.Low_End (K), M) + 1
                    .. Dimension'Min (F.Line_End (K), M)
                  loop
                     I := Index'Min (F.Line_Row (K, E), M);
                     Factor := Plus_Product
                       (Factor, -Y (I), F.Line_Value (K, E));
                  end loop;
                  Y (R) := Ratio (Factor, F.Pivot (K));
               end if;
            end loop;
         end if;
         --  What the steps left in the rows of the updates does not count.
         for K in 1 .. Updates (F) loop
            R := Index'Min (F.Update_At (K), M);
            if F.Step_At (R) = M + K then
               Y (R) := 0.0;
            end if;
         end loop;
         for K in 1 .. Updates (F) loop
            R := Index'Min (F.Update_At (K), M);
            if F.Step_At (R) = M + K then
               Factor := Value (K);
               for E in 1 .. Dimension'Min (F.Update_Size (K), M) loop
                  I := Index'Min (F.Update_Row (K, E), M);
                  Factor := Plus_Product
                    (Factor, -Y (I), F.Update_Value (K, E));
               end loop;
               Y (R) := Ratio (Factor, F.Update_Pivot (K));
            end if;
         end loop;
      end Run;
   begin
      Run (F, Y);
   end Solve_Upper_Transposed;

   procedure Solve_Lower_Transposed (F : Factors; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => F.Num_Rows > 0
       and then Y'First = 1 and then Y'Last = F.Num_Rows
   is
      M : constant Index := F.Num_Rows;
      N : constant Index := F.Num_Vars;
      subtype Sized_Factors is Factors (N, M);
      subtype Column is Number_Vector (1 .. M);

      procedure Run (F : Sized_Factors; Y : in out Column)
      with Inline_Always
      is
         Factor : Number;
         I, R   : Index;
      begin
         for K in reverse 1 .. Updates (F) loop
            Factor := Y (Index'Min (F.Update_At (K), M));
            if Factor /= 0.0 then
               for E in 1 .. Dimension'Min (F.Eta_Size (K), M) loop
                  I := Index'Min (F.Eta_Row (K, E), M);
                  Y (I) := Plus_Product (Y (I), Factor, F.Eta_Value (K, E));
               end loop;
            end if;
         end loop;
         if F.Has_Rows then
            for K in reverse F.First_Low .. M loop
               Factor := Y (Index'Min (F.Pivot_Row (K), M));
               if Factor /= 0.0 then
                  for E in M + 1 - Dimension'Min (F.Back_Low (K), M) .. M loop
                     I := Index'Min (F.Line_Row (K, E), M);
                     Y (I) := Plus_Product
                       (Y (I), -Factor, F.Line_Value (K, E));
                  end loop;
               end if;
            end loop;
         else
            for K in reverse F.First_Low .. M loop
               R := Index'Min (F.Pivot_Row (K), M);
               Factor := Y (R);
               for E in 1 .. Dimension'Min (F.Low_End (K), M) loop
                  I := Index'Min (F.Line_Row (K, E), M);
                  Factor := Plus_Product (Factor, -Y (I), F.Line_Value (K, E));
               end loop;
               Y (R) := Factor;
            end loop;
         end if;
      end Run;
   begin
      Run (F, Y);
   end Solve_Lower_Transposed;

   procedure Solve (F : Factors; Y : in out Number_Vector) is
   begin
      if F.Num_Rows > 0 then
         Solve_Lower (F, Y);
         Solve_Upper (F, Y);
      end if;
   end Solve;

   procedure Solve_Transposed (F : Factors; Y : in out Number_Vector) is
   begin
      if F.Num_Rows > 0 then
         Solve_Upper_Transposed (F, 1, Y);
         Solve_Lower_Transposed (F, Y);
      end if;
   end Solve_Transposed;

   -------------
   -- Updates --
   -------------

   procedure Solve_Entering (F : in out Factors; Y : in out Number_Vector) is
      K    : Index;
      Size : Dimension := 0;
   begin
      if F.Num_Rows = 0 then
         return;
      end if;
      Solve_Lower (F, Y);
      if not Is_Full (F) then
         --  This is the column that Update puts into the upper factor.
         K := F.Num_Updates + 1;
         for I in Y'Range loop
            if abs Y (I) > Tiny then
               Size := Size + 1;
               F.Update_Row (K, Size) := I;
               F.Update_Value (K, Size) := Y (I);
            end if;
            pragma Loop_Invariant (Size <= I);
         end loop;
         F.Update_Size (K) := Size;
      end if;
      Solve_Upper (F, Y);
   end Solve_Entering;

   procedure Solve_Row
     (F : in out Factors; R : Index; Y : out Number_Vector)
   is
      K    : Index;
      Size : Dimension := 0;
   begin
      Y := [others => 0.0];
      Y (R) := 1.0;
      Solve_Upper_Transposed (F, F.Step_At (R), Y);
      if not Is_Full (F) then
         --  But for a factor, these are the multiples of the other rows that
         --  eliminate row R from the upper factor.
         K := F.Num_Updates + 1;
         for I in Y'Range loop
            if abs Y (I) > Tiny and then I /= R then
               Size := Size + 1;
               F.Eta_Row (K, Size) := I;
               F.Eta_Value (K, Size) := Y (I);
            end if;
            pragma Loop_Invariant (Size <= I);
         end loop;
         F.Eta_Size (K) := Size;
      end if;
      Solve_Lower_Transposed (F, Y);
   end Solve_Row;

   procedure Update (F : in out Factors; R : Index; Pivot : Number) is
      Step : constant Positive := F.Step_At (R);
      Old  : constant Number :=
        (if Step <= F.Num_Rows then F.Pivot (Step)
         else F.Update_Pivot
                (Integer'Min (Step - F.Num_Rows, Max_Updates)));
      K    : Index;
   begin
      if Is_Full (F) then
         return;
      end if;
      K := F.Num_Updates + 1;
      for E in 1 .. Eta_Length (F, K) loop
         F.Eta_Value (K, E) := Plus_Product (0.0, F.Eta_Value (K, E), Old);
      end loop;
      for E in 1 .. Update_Length (F, K) loop
         if F.Update_Row (K, E) = R then
            F.Update_Value (K, E) := 0.0;
         end if;
      end loop;
      F.Update_At (K) := R;
      F.Update_Pivot (K) := Plus_Product (0.0, Pivot, Old);
      F.Step_At (R) := F.Num_Rows + K;
      F.Num_Updates := K;
   end Update;

   procedure Add_Column
     (Model  : Dense_Problem;
      F      : Factors;
      J      : Index;
      Factor : Number;
      Y      : in out Number_Vector)
   is
      I : Index;
   begin
      for E in 1 .. Col_Length (F, J) loop
         I := Row_Of (F, F.Col_Row (J, E));
         Y (I) := Plus_Product (Y (I), Factor, Scaled (Model, F, I, J));
      end loop;
   end Add_Column;

   procedure Add_Rows
     (F    : Factors;
      Sign : Number;
      Y    : Number_Vector;
      Line : in out Number_Vector)
   is
      M : constant Dimension := F.Num_Rows;
      N : constant Index := F.Num_Vars;
      subtype Sized_Factors is Factors (N, M);
      subtype Column is Number_Vector (1 .. M);
      subtype Long_Row is Number_Vector (1 .. N);

      procedure Run (F : Sized_Factors; Y : Column; Line : in out Long_Row)
      with Inline_Always
      is
         Factor : Number;
         J      : Index;
      begin
         for I in 1 .. M loop
            if Y (I) /= 0.0 then
               Factor := Clamp (Sign * Y (I));
               for E in 1 .. Dimension'Min (F.Row_Size (I), N) loop
                  J := Index'Min (F.Row_Col (I, E), N);
                  Line (J) := Plus_Product
                    (Line (J), Factor, F.Row_Value (I, E));
               end loop;
            end if;
         end loop;
      end Run;
   begin
      Run (F, Y, Line);
   end Add_Rows;

end Optimization.Basis;
