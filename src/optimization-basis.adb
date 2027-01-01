pragma Ada_2022;

package body Optimization.Basis
  with SPARK_Mode
is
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
         end loop;
         F.Row_Size (I) := Size;
      end loop;
   end Load;

   -------------
   -- Factors --
   -------------

   --  Column J, whose entries are in Part and whose rows in Listed (1 ..
   --  Size), is eliminated with row R.
   procedure Take_Pivot
     (F : in out Factors; R, J : Index; Size : Dimension)
   is
      Value : constant Number := F.Part (R);
      K     : Index;
      Last  : Dimension := 0;
      I     : Index;
   begin
      F.Num_Pivots := F.Num_Pivots + 1;
      K := F.Num_Pivots;
      F.Order (K) := J;
      F.Pivot_Row (K) := R;
      F.Pivot (K) := Value;
      F.Is_Open (R) := False;
      F.Waits (J) := False;
      for E in 1 .. Size loop
         I := F.Listed (E);
         if F.Is_Open (I) and then abs F.Part (I) > Tiny then
            Last := Last + 1;
            F.Line_Row (J, Last) := I;
            F.Line_Value (J, Last) := Clamp (F.Part (I) / Value);
         end if;
      end loop;
      F.Low_End (K) := Last;
      for E in 1 .. Size loop
         I := F.Listed (E);
         if I /= R and then not F.Is_Open (I) and then abs F.Part (I) > Tiny
         then
            Last := Last + 1;
            F.Line_Row (J, Last) := I;
            F.Line_Value (J, Last) := F.Part (I);
         end if;
      end loop;
      F.Line_End (K) := Last;
   end Take_Pivot;

   --  The entries of column J of A
   procedure List_Column
     (Model : Dense_Problem; F : in out Factors; J : Index;
      Size  : out Dimension)
   is
      I : Index;
   begin
      Size := F.Col_Size (J);
      for E in 1 .. Size loop
         I := F.Col_Row (J, E);
         F.Listed (E) := I;
         F.Is_Listed (I) := True;
         F.Part (I) := Scaled (Model, F, I, J);
      end loop;
   end List_Column;

   procedure Clear_List (F : in out Factors; Size : Dimension) is
   begin
      for E in 1 .. Size loop
         F.Is_Listed (F.Listed (E)) := False;
         F.Part (F.Listed (E)) := 0.0;
      end loop;
   end Clear_List;

   --  Takes from column J what the steps from First on take.
   procedure Eliminate
     (F : in out Factors; First : Index; Size : in out Dimension)
   is
      Factor : Number;
      I, J   : Index;
   begin
      for K in First .. F.Num_Pivots loop
         Factor := F.Part (F.Pivot_Row (K));
         if Factor /= 0.0 then
            J := F.Order (K);
            for E in 1 .. F.Low_End (K) loop
               I := F.Line_Row (J, E);
               if not F.Is_Listed (I) then
                  F.Is_Listed (I) := True;
                  Size := Size + 1;
                  F.Listed (Size) := I;
               end if;
               F.Part (I) :=
                 Plus_Product (F.Part (I), -Factor, F.Line_Value (J, E));
            end loop;
         end if;
      end loop;
   end Eliminate;

   --  The open row with the fewest entries among those whose entry in the
   --  column is large enough; 0 if there is none
   procedure Choose_Row
     (F : Factors; Size : Dimension; R : out Dimension)
   is
      Largest : Number := 0.0;
      I       : Index;
   begin
      R := 0;
      for E in 1 .. Size loop
         I := F.Listed (E);
         if F.Is_Open (I) then
            Largest := Long_Float'Max (Largest, abs F.Part (I));
         end if;
      end loop;
      if Largest < Least_Pivot then
         return;
      end if;
      for E in 1 .. Size loop
         I := F.Listed (E);
         if F.Is_Open (I) and then abs F.Part (I) >= Share * Largest
           and then
             (R = 0 or else F.Row_Count (I) < F.Row_Count (R)
              or else (F.Row_Count (I) = F.Row_Count (R)
                       and then abs F.Part (I) > abs F.Part (R)))
         then
            R := I;
         end if;
      end loop;
   end Choose_Row;

   procedure Factorize
     (Model     : Dense_Problem;
      F         : in out Factors;
      Col_Place : in out Place_Vector;
      Row_Place : in out Place_Vector;
      B_Var     : in out Variable_Vector)
   is
      Top, Size, R : Dimension;
      First        : Index;
      I, J         : Index;
      Bound        : Dimension;
      Least        : Dimension;
   begin
      F.Num_Pivots := 0;
      F.Num_Updates := 0;
      for I in 1 .. F.Num_Rows loop
         F.Is_Open (I) := Row_Place (I) /= Basic;
         F.Row_Count (I) := 0;
      end loop;

      --  Columns with one open row leave no multiples behind.
      Top := 0;
      for J in 1 .. F.Num_Vars loop
         F.Waits (J) := Col_Place (J) = Basic;
         F.Col_Count (J) := 0;
         if F.Waits (J) then
            for E in 1 .. F.Col_Size (J) loop
               I := F.Col_Row (J, E);
               if F.Is_Open (I) then
                  F.Col_Count (J) := F.Col_Count (J) + 1;
                  F.Row_Count (I) := F.Row_Count (I) + 1;
               end if;
            end loop;
            if F.Col_Count (J) = 1 then
               Top := Top + 1;
               F.Next_Col (Top) := J;
            end if;
         end if;
      end loop;
      for Step in 1 .. F.Num_Vars loop
         exit when Top = 0;
         J := F.Next_Col (Top);
         Top := Top - 1;
         if F.Waits (J) and then F.Col_Count (J) = 1 then
            List_Column (Model, F, J, Size);
            Choose_Row (F, Size, R);
            if R /= 0 then
               Take_Pivot (F, R, J, Size);
               for E in 1 .. F.Row_Size (R) loop
                  I := F.Row_Col (R, E);
                  if F.Waits (I) then
                     F.Col_Count (I) := F.Col_Count (I) - 1;
                     if F.Col_Count (I) = 1 then
                        Top := Top + 1;
                        F.Next_Col (Top) := I;
                     end if;
                  end if;
               end loop;
            end if;
            Clear_List (F, Size);
         end if;
      end loop;
      F.First_Low := F.Num_Pivots + 1;

      --  A row with an entry in one column only: the multiples that its step
      --  takes are zero for the columns after it.
      Top := 0;
      for I in 1 .. F.Num_Rows loop
         if F.Is_Open (I) and then F.Row_Count (I) = 1 then
            Top := Top + 1;
            B_Var (Top) := I;
         end if;
      end loop;
      for Step in 1 .. F.Num_Rows loop
         exit when Top = 0;
         R := B_Var (Top);
         Top := Top - 1;
         if F.Is_Open (R) and then F.Row_Count (R) = 1 then
            for E in 1 .. F.Row_Size (R) loop
               J := F.Row_Col (R, E);
               exit when F.Waits (J);
            end loop;
            if F.Waits (J) then
               List_Column (Model, F, J, Size);
               declare
                  Largest : Number := 0.0;
               begin
                  for E in 1 .. Size loop
                     if F.Is_Open (F.Listed (E)) then
                        Largest := Long_Float'Max
                          (Largest, abs F.Part (F.Listed (E)));
                     end if;
                  end loop;
                  if abs F.Part (R)
                       >= Long_Float'Max (Least_Pivot, Share * Largest)
                  then
                     Take_Pivot (F, R, J, Size);
                     for E in 1 .. Size loop
                        I := F.Listed (E);
                        if F.Is_Open (I) then
                           F.Row_Count (I) := F.Row_Count (I) - 1;
                           if F.Row_Count (I) = 1 then
                              Top := Top + 1;
                              B_Var (Top) := I;
                           end if;
                        end if;
                     end loop;
                  end if;
               end;
               Clear_List (F, Size);
            end if;
         end if;
      end loop;

      --  The rest, columns with few entries first
      First := F.Num_Pivots + 1;
      Bound := 2;
      loop
         Least := Dimension'Last;
         for J in 1 .. F.Num_Vars loop
            if F.Waits (J) then
               if F.Col_Count (J) <= Bound then
                  List_Column (Model, F, J, Size);
                  Eliminate (F, First, Size);
                  Choose_Row (F, Size, R);
                  if R /= 0 then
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
         Bound := Dimension'Max (Least, Bound + Bound / 4);
      end loop;

      for I in 1 .. F.Num_Rows loop
         if F.Is_Open (I) then
            Row_Place (I) := Basic;
         end if;
         B_Var (I) := F.Num_Vars + I;
      end loop;
      for K in 1 .. F.Num_Pivots loop
         B_Var (F.Pivot_Row (K)) := F.Order (K);
      end loop;
   end Factorize;

   procedure Solve (F : Factors; Y : in out Number_Vector) is
      Factor : Number;
      I, J   : Index;
   begin
      for K in F.First_Low .. F.Num_Pivots loop
         Factor := Y (F.Pivot_Row (K));
         if Factor /= 0.0 then
            J := F.Order (K);
            for E in 1 .. F.Low_End (K) loop
               I := F.Line_Row (J, E);
               Y (I) := Plus_Product (Y (I), -Factor, F.Line_Value (J, E));
            end loop;
         end if;
      end loop;
      for K in reverse 1 .. F.Num_Pivots loop
         Factor := Y (F.Pivot_Row (K));
         if Factor /= 0.0 then
            J := F.Order (K);
            Factor := Clamp (Factor / F.Pivot (K));
            Y (F.Pivot_Row (K)) := Factor;
            for E in F.Low_End (K) + 1 .. F.Line_End (K) loop
               I := F.Line_Row (J, E);
               Y (I) := Plus_Product (Y (I), -Factor, F.Line_Value (J, E));
            end loop;
         end if;
      end loop;
      for K in 1 .. F.Num_Updates loop
         Factor := Y (F.Update_At (K));
         if Factor /= 0.0 then
            Factor := Clamp (Factor / F.Update_Pivot (K));
            Y (F.Update_At (K)) := Factor;
            for E in 1 .. F.Update_Size (K) loop
               I := F.Update_Row (K, E);
               Y (I) := Plus_Product (Y (I), -Factor, F.Update_Value (K, E));
            end loop;
         end if;
      end loop;
   end Solve;

   procedure Solve_Transposed (F : Factors; Y : in out Number_Vector) is
      Sum : Number;
      J   : Index;
   begin
      for K in reverse 1 .. F.Num_Updates loop
         Sum := Y (F.Update_At (K));
         for E in 1 .. F.Update_Size (K) loop
            Sum := Plus_Product
              (Sum, -Y (F.Update_Row (K, E)), F.Update_Value (K, E));
         end loop;
         Y (F.Update_At (K)) := Clamp (Sum / F.Update_Pivot (K));
      end loop;
      for K in 1 .. F.Num_Pivots loop
         J := F.Order (K);
         Sum := Y (F.Pivot_Row (K));
         for E in F.Low_End (K) + 1 .. F.Line_End (K) loop
            Sum := Plus_Product
              (Sum, -Y (F.Line_Row (J, E)), F.Line_Value (J, E));
         end loop;
         Y (F.Pivot_Row (K)) := Clamp (Sum / F.Pivot (K));
      end loop;
      for K in reverse F.First_Low .. F.Num_Pivots loop
         if F.Low_End (K) > 0 then
            J := F.Order (K);
            Sum := Y (F.Pivot_Row (K));
            for E in 1 .. F.Low_End (K) loop
               Sum := Plus_Product
                 (Sum, -Y (F.Line_Row (J, E)), F.Line_Value (J, E));
            end loop;
            Y (F.Pivot_Row (K)) := Sum;
         end if;
      end loop;
   end Solve_Transposed;

   procedure Update (F : in out Factors; R : Index; Column : Number_Vector) is
      K    : Index;
      Size : Dimension := 0;
   begin
      F.Num_Updates := F.Num_Updates + 1;
      K := F.Num_Updates;
      F.Update_At (K) := R;
      F.Update_Pivot (K) := Column (R);
      for I in Column'Range loop
         if abs Column (I) > Tiny and then I /= R then
            Size := Size + 1;
            F.Update_Row (K, Size) := I;
            F.Update_Value (K, Size) := Column (I);
         end if;
      end loop;
      F.Update_Size (K) := Size;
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
      for E in 1 .. F.Col_Size (J) loop
         I := F.Col_Row (J, E);
         Y (I) := Plus_Product (Y (I), Factor, Scaled (Model, F, I, J));
      end loop;
   end Add_Column;

   procedure Add_Rows
     (Model : Dense_Problem;
      F     : Factors;
      Sign  : Number;
      Y     : Number_Vector;
      Line  : in out Number_Vector)
   is
      Factor : Number;
      J      : Index;
   begin
      for I in Y'Range loop
         if Y (I) /= 0.0 then
            Factor := Clamp (Sign * Y (I) * F.Row_Scale (I));
            for E in 1 .. F.Row_Size (I) loop
               J := F.Row_Col (I, E);
               Line (J) := Plus_Product
                 (Line (J), Factor, Model.A (I, J) * F.Col_Scale (J));
            end loop;
         end if;
      end loop;
   end Add_Rows;

end Optimization.Basis;
