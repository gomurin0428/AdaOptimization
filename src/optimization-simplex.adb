pragma Ada_2022;

package body Optimization.Simplex
  with SPARK_Mode
is
   --  Prices up to this size count as zero until the end.
   Floor : constant := 1.0E-9;

   --  The weight of a row in the dual method is the square of the length of
   --  that row of the inverse of B, and no less than this.
   Least_Weight : constant := 1.0E-4;

   -------------
   -- Numbers --
   -------------

   --  Small functions, so that the proof that a number stays in its range
   --  does not have to look at the state around it

   function Larger (A, B : Number) return Number is (if A > B then A else B)
   with Global => null;

   function Smaller (A, B : Number) return Number is (if A < B then A else B)
   with Global => null;

   function Plus (A, B : Number) return Number is (Clamp (A + B))
   with Global => null;

   function Scaled_Size (A : Coeff_Float; Scale : Scale_Factor) return Number
   is
     (abs A * Scale)
   with Global => null;

   function Over_Square (A, Pivot : Number) return Number is
     (Clamp (A / (Pivot * Pivot)))
   with Global => null, Pre => abs Pivot >= Pivot_Floor;

   --  How much is to be gained from a row whose value misses its bound by
   --  Miss, or from a column with the price Miss, if it has this weight
   function Worth (Miss, Weight : Number) return Number is
     (Ratio (Plus_Product (0.0, Miss, Miss), Larger (Least_Weight, Weight)))
   with Global => null;

   --  Weight * (Rate / Pivot) ** 2
   function Weight_At (Rate, Pivot, Weight : Number) return Number is
     (Plus_Product
        (0.0, Plus_Product (0.0, Ratio (Rate, Pivot), Ratio (Rate, Pivot)),
         Weight))
   with Global => null;

   -------------
   -- Vectors --
   -------------

   --  As in Optimization.Basis, the loops that take the most time are in
   --  procedures Run that get their arrays with sizes that are constants.

   --  List (1 .. Size): where X is not zero
   procedure List_Entries
     (X : Number_Vector; List : in out Index_Vector; Size : out Dimension)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last in Dimension
       and then List'First = 1 and then List'Last = X'Last,
     Post   => Size <= X'Last
   is
      N : constant Dimension := X'Last;
      subtype Numbers is Number_Vector (1 .. N);
      subtype Indexes is Index_Vector (1 .. N);

      procedure Run
        (X : Numbers; List : in out Indexes; Size : out Dimension)
      with Inline_Always
      is
      begin
         Size := 0;
         for I in 1 .. N loop
            --  Without a branch, which processors often predict wrongly here
            List (Size + 1) := I;
            Size := Size + Boolean'Pos (abs X (I) > 0.0);
            pragma Loop_Invariant (Size <= I);
         end loop;
      end Run;
   begin
      Run (X, List, Size);
   end List_Entries;

   --  Y + Factor * X, for an X that is zero but at List (1 .. Size)
   procedure Add_Listed
     (X      : Number_Vector;
      List   : Index_Vector;
      Size   : Dimension;
      Factor : Number;
      Y      : in out Number_Vector)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last in Dimension
       and then List'First = 1 and then List'Last = X'Last
       and then Y'First = 1 and then Y'Last = X'Last
   is
      N : constant Dimension := X'Last;
      subtype Numbers is Number_Vector (1 .. N);
      subtype Indexes is Index_Vector (1 .. N);

      procedure Run (X : Numbers; List : Indexes; Y : in out Numbers)
      with Inline_Always
      is
         I : Index;
      begin
         for E in 1 .. Dimension'Min (Size, N) loop
            I := Index'Min (List (E), N);
            Y (I) := Plus_Product (Y (I), Factor, X (I));
         end loop;
      end Run;
   begin
      Run (X, List, Y);
   end Add_Listed;

   ---------------
   -- Variables --
   ---------------

   --  What belongs to the variable V, which is one of X or a slack

   function Place_Of (S : State; V : Variable) return Place is
     (if V > S.Num_Vars then S.Row_Place (V - S.Num_Vars)
      else S.Col_Place (V))
   with Global => null, Pre => V <= Num_All (S);

   function Low_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then S.Row_Low (V - S.Num_Vars)
      else S.Col_Low (V))
   with Global => null, Pre => V <= Num_All (S);

   function High_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then S.Row_High (V - S.Num_Vars)
      else S.Col_High (V))
   with Global => null, Pre => V <= Num_All (S);

   function Price_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then -S.Row_Price (V - S.Num_Vars)
      else S.Col_Price (V))
   with Global => null, Pre => V <= Num_All (S);

   --  The distance of its bounds; Limit if it lacks one
   function Width_Of (S : State; V : Variable) return Number is
     (if Has_Low (Low_Of (S, V)) and then Has_High (High_Of (S, V))
      then Clamp (High_Of (S, V) - Low_Of (S, V)) else Limit)
   with Global => null, Pre => V <= Num_All (S);

   --  The value of a variable outside the basis
   function Held (Where : Place; Low, High : Number) return Number is
     (case Where is
         when At_Lower => Low,
         when At_Upper => High,
         when others   => 0.0)
   with Global => null;

   function Held_Value (S : State; V : Variable) return Number is
     (Held (Place_Of (S, V), Low_Of (S, V), High_Of (S, V)))
   with Global => null, Pre => V <= Num_All (S);

   procedure Put (S : in out State; V : Variable; Where : Place)
   with Global => null, Pre => V <= Num_All (S)
   is
   begin
      if V > S.Num_Vars then
         S.Row_Place (V - S.Num_Vars) := Where;
      else
         S.Col_Place (V) := Where;
      end if;
   end Put;

   --  The variable at position I of the basis. As in Row_Of, it is held to
   --  those that exist.
   function Basic_At (S : State; I : Index) return Variable is
     (Variable'Min (S.B_Var (I), Num_All (S)))
   with
     Global => null,
     Pre    => I <= S.Num_Rows,
     Post   => Basic_At'Result <= Num_All (S);

   ---------------
   -- The state --
   ---------------

   --  The scales of the rows that even out the sizes of their entries
   procedure Scale_Rows (Model : Dense_Problem; F : in out Factors)
   with Global => null, Pre => Same_Size (Model, F)
   is
      Least, Greatest, Size : Number;
      J                     : Index;
   begin
      for I in 1 .. F.Num_Rows loop
         Least := Limit;
         Greatest := 0.0;
         for E in 1 .. Row_Length (F, I) loop
            J := Col_Of (F, F.Row_Col (I, E));
            Size := Scaled_Size (Model.A (I, J), F.Col_Scale (J));
            Least := Smaller (Least, Size);
            Greatest := Larger (Greatest, Size);
         end loop;
         F.Row_Scale (I) := Balance (Least, Greatest);
      end loop;
   end Scale_Rows;

   --  The same for the columns
   procedure Scale_Columns (Model : Dense_Problem; F : in out Factors)
   with Global => null, Pre => Same_Size (Model, F)
   is
      Least, Greatest, Size : Number;
      I                     : Index;
   begin
      for J in 1 .. F.Num_Vars loop
         Least := Limit;
         Greatest := 0.0;
         for E in 1 .. Col_Length (F, J) loop
            I := Row_Of (F, F.Col_Row (J, E));
            Size := Scaled_Size (Model.A (I, J), F.Row_Scale (I));
            Least := Smaller (Least, Size);
            Greatest := Larger (Greatest, Size);
         end loop;
         F.Col_Scale (J) := Balance (Least, Greatest);
      end loop;
   end Scale_Columns;

   --  The size of the largest cost, for the scales of the columns
   function Largest_Cost (Model : Dense_Problem; F : Factors) return Number
   with Global => null, Pre => Same_Size (Model, F)
   is
      Largest : Number := 0.0;
   begin
      for J in 1 .. F.Num_Vars loop
         Largest := Larger
           (Largest, Scaled_Size (Model.Cost (J), F.Col_Scale (J)));
      end loop;
      return Largest;
   end Largest_Cost;

   procedure Set_Scales (Model : Dense_Problem; S : in out State)
   with
     Global => null,
     Pre    => Same_Size (Model, S),
     Post   => Is_Stopped (S) = Is_Stopped (S)'Old
   is
      Largest : Number;
   begin
      S.F.Col_Scale := [others => 1.0];
      for Pass in 1 .. 2 loop
         Scale_Rows (Model, S.F);
         Scale_Columns (Model, S.F);
      end loop;
      Load_Values (Model, S.F);
      Largest := Largest_Cost (Model, S.F);
      S.Cost_Scale := Balance (Largest, Largest);
   end Set_Scales;

   procedure Start (Model : Dense_Problem; S : in out State) is
   begin
      Load (Model, S.F);
      Set_Scales (Model, S);
      S.Col_Place := [others => At_Lower];
      S.Row_Place := [others => Basic];
      S.Weight := [others => 1.0];
      Factorize (Model, S.F, S.Col_Place, S.Row_Place, S.B_Var);
      S.Is_Loaded := True;
   end Start;

   procedure Set_Costs (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S)
   is
      Cost : Number;
   begin
      for J in 1 .. S.Num_Vars loop
         Cost := Model.Cost (J) * S.F.Col_Scale (J) * S.Cost_Scale;
         S.Cost (J) := (if Model.Sense = Minimize then Cost else -Cost);
         S.Cost_Size (J) := abs Cost;
      end loop;
   end Set_Costs;

   procedure Refactor (Model : Dense_Problem; S : in out State) is
      V : Variable;
   begin
      --  The weights belong to the variables, whose positions change. One that
      --  was not in the basis begins with 1.0.
      S.Other := [others => 1.0];
      S.Saved := [others => 1.0];
      for I in 1 .. S.Num_Rows loop
         V := Basic_At (S, I);
         if V > S.Num_Vars then
            S.Other (V - S.Num_Vars) := S.Weight (I);
         else
            S.Saved (V) := S.Weight (I);
         end if;
      end loop;
      Factorize (Model, S.F, S.Col_Place, S.Row_Place, S.B_Var);
      for I in 1 .. S.Num_Rows loop
         V := Basic_At (S, I);
         S.Weight (I) :=
           (if V > S.Num_Vars then S.Other (V - S.Num_Vars)
            else S.Saved (V));
      end loop;
   end Refactor;

   --  Where a variable outside the basis is, if it was at Where before and
   --  now has these bounds
   function New_Place (Where : Place; Low, High : Number) return Place is
     (if Where = At_Upper and then Has_High (High) then At_Upper
      elsif Has_Low (Low) then At_Lower
      elsif Has_High (High) then At_Upper
      else At_Zero)
   with Global => null;

   --  The bounds in scaled numbers, and the variables outside the basis at one
   --  that they have
   procedure Set_Bounds (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S)
   is
   begin
      for J in 1 .. S.Num_Vars loop
         S.Col_Low (J) :=
           (if Has_Lower (Model.Lower (J))
            then Model.Lower (J) / S.F.Col_Scale (J) else -No_Bound);
         S.Col_High (J) :=
           (if Has_Upper (Model.Upper (J))
            then Model.Upper (J) / S.F.Col_Scale (J) else No_Bound);
         if S.Col_Place (J) /= Basic then
            S.Col_Place (J) :=
              New_Place (S.Col_Place (J), S.Col_Low (J), S.Col_High (J));
         end if;
      end loop;
      for I in 1 .. S.Num_Rows loop
         S.Row_Low (I) :=
           (if Has_Upper (Model.Row_Max (I))
            then -Model.Row_Max (I) * S.F.Row_Scale (I) else -No_Bound);
         S.Row_High (I) :=
           (if Has_Lower (Model.Row_Min (I))
            then -Model.Row_Min (I) * S.F.Row_Scale (I) else No_Bound);
         if S.Row_Place (I) /= Basic then
            S.Row_Place (I) :=
              New_Place (S.Row_Place (I), S.Row_Low (I), S.Row_High (I));
         end if;
      end loop;
   end Set_Bounds;

   --  The values of the basic variables, and their bounds
   procedure Set_Values (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S)
   is
      V     : Variable;
      Value : Number;
   begin
      for I in 1 .. S.Num_Rows loop
         S.B_Value (I) :=
           -Held (S.Row_Place (I), S.Row_Low (I), S.Row_High (I));
      end loop;
      for J in 1 .. S.Num_Vars loop
         Value := Held (S.Col_Place (J), S.Col_Low (J), S.Col_High (J));
         if Value /= 0.0 then
            Add_Column (Model, S.F, J, -Value, S.B_Value);
         end if;
      end loop;
      Solve (S.F, S.B_Value);
      for I in 1 .. S.Num_Rows loop
         V := Basic_At (S, I);
         S.B_Low (I) := Low_Of (S, V);
         S.B_High (I) := High_Of (S, V);
      end loop;
   end Set_Values;

   --  What a unit of V costs in the phase at hand. Set_Phase adds what it
   --  costs in phase one to be beyond a bound.
   function Cost_Of
     (S : State; V : Variable; Phase_One : Boolean) return Number
   is
     (if V > S.Num_Vars then 0.0
      elsif Phase_One then S.Shift (V)
      else Plus (S.Cost (V), S.Shift (V)))
   with Global => null, Pre => V <= Num_All (S);

   procedure Set_Basic_Costs (S : in out State)
   with Global => null
   is
   begin
      for I in 1 .. S.Num_Rows loop
         S.B_Cost (I) := Cost_Of (S, Basic_At (S, I), Phase_One => False);
      end loop;
   end Set_Basic_Costs;

   --  The prices for the costs of the basic variables in B_Cost
   procedure Set_Prices
     (Model : Dense_Problem; S : in out State; Phase_One : Boolean)
   with Global => null, Pre => Same_Size (Model, S)
   is
   begin
      S.Row_Price := S.B_Cost;
      Solve_Transposed (S.F, S.Row_Price);
      for J in 1 .. S.Num_Vars loop
         S.Col_Price (J) := Cost_Of (S, J, Phase_One);
      end loop;
      Add_Rows (S.F, -1.0, S.Row_Price, S.Col_Price);
   end Set_Prices;

   --  Col_Price, what the multipliers in Row_Price leave of the costs, in
   --  Saved the sizes of the terms of these sums, and in Sums those of the
   --  products and of the partial sums
   procedure Set_Column_Prices
     (Model : Dense_Problem; S : in out State; Phase_One : Boolean)
   with Global => null, Pre => Same_Size (Model, S)
   is
      V            : Variable;
      J            : Index;
      Factor, Term : Number;
   begin
      for J in 1 .. S.Num_Vars loop
         S.Col_Price (J) := Cost_Of (S, J, Phase_One);
         S.Saved (J) :=
           (if Phase_One then abs S.Shift (J) else S.Cost_Size (J));
      end loop;
      S.Sums := [others => 0.0];
      if Phase_One then
         for I in 1 .. S.Num_Rows loop
            V := Basic_At (S, I);
            if V <= S.Num_Vars then
               S.Col_Price (V) := S.B_Cost (I);
               S.Saved (V) := abs S.B_Cost (I);
            end if;
         end loop;
      end if;
      for I in 1 .. S.Num_Rows loop
         if S.Row_Price (I) /= 0.0 then
            Factor := Clamp (S.Row_Price (I) * S.F.Row_Scale (I));
            for E in 1 .. Row_Length (S.F, I) loop
               J := Col_Of (S.F, S.F.Row_Col (I, E));
               Term := Clamp (Factor * (Model.A (I, J) * S.F.Col_Scale (J)));
               S.Col_Price (J) := Plus (S.Col_Price (J), -Term);
               S.Saved (J) := Plus (S.Saved (J), abs Term);
               S.Sums (J) := Plus
                 (S.Sums (J), Plus (abs Term, abs S.Col_Price (J)));
            end loop;
         end if;
      end loop;
   end Set_Column_Prices;

   --  The prices from A itself. Two corrections make up for the errors of the
   --  factors: they bring the prices of the basic variables back to zero, or
   --  close to it relative to their terms. What is no more than a rounding
   --  error becomes zero.
   procedure Set_True_Prices
     (Model : Dense_Problem; S : in out State; Phase_One : Boolean)
   with Global => null, Pre => Same_Size (Model, S)
   is
      Passes  : constant := 2;
      V       : Variable;
      Size    : Number;
      Largest : Number;
   begin
      for Pass in 1 .. Passes loop
         Set_Column_Prices (Model, S, Phase_One);
         Largest := 0.0;
         for I in 1 .. S.Num_Rows loop
            V := Basic_At (S, I);
            if V > S.Num_Vars then
               S.Row (I) := Clamp
                 ((if Phase_One then S.B_Cost (I) else 0.0)
                  - S.Row_Price (V - S.Num_Vars));
            else
               S.Row (I) := S.Col_Price (V);
               Size := S.Saved (V);
               if Pass = Passes
                 and then abs S.Row (I) <= S.Col_Noise * Size
               then
                  --  Just a rounding error of its own terms, but it may be
                  --  more than all the terms of another variable.
                  S.Row (I) := 0.0;
                  Size := 0.0;
               end if;
               Largest := Larger (Largest, Size);
            end if;
         end loop;
         Solve_Transposed (S.F, S.Row);
         for I in 1 .. S.Num_Rows loop
            S.Row_Price (I) := Clamp (S.Row_Price (I) + S.Row (I));
            if (S.Row_Place (I) = Basic and then not Phase_One)
              or else abs S.Row_Price (I) <= Row_Noise * Largest
            then
               S.Row_Price (I) := 0.0;
            end if;
         end loop;
      end loop;
      Set_Column_Prices (Model, S, Phase_One);
      for J in 1 .. S.Num_Vars loop
         if S.Col_Place (J) = Basic
           or else abs S.Col_Price (J) <= S.Col_Noise * S.Saved (J)
         then
            S.Col_Price (J) := 0.0;
         end if;
      end loop;
   end Set_True_Prices;

   --  The reduced cost of the variable X (V) for the costs of the problem
   function Own_Price (S : State; V : Index) return Number is
     (Clamp (S.Col_Price (V) - S.Shift (V)))
   with
     Global => null,
     Pre    => V <= S.Num_Vars;

   --  What the proof loses on the variable X (V) with the value X
   function Loss_Of (S : State; V : Index; X : Number) return Number is
     (Loss (Own_Price (S, V), Price_Error (S.Sums (V)), X, S.Col_Low (V),
            S.Col_High (V)))
   with
     Global => null,
     Pre    => V <= S.Num_Vars;

   procedure Set_Shift
     (S          : in out State;
      V          : Index;
      X, Most    : Number;
      Is_Changed : in out Boolean)
   with
     Global => null,
     Pre    => V <= S.Num_Vars
   is
      --  As in Optimization.Tableau
      Shift : constant Number := Shift_For
        (S.Shift (V), Own_Price (S, V), Price_Error (S.Sums (V)),
         S.Col_Noise * S.Saved (V), Clamp (4.0 * S.Col_Noise * S.Saved (V)),
         X, S.Col_Low (V), S.Col_High (V), Most);
   begin
      if Shift /= S.Shift (V) then
         S.Shift (V) := Shift;
         Is_Changed := True;
      end if;
   end Set_Shift;

   --  As Set_Shifts in Optimization.Tableau. Uses what Set_True_Prices leaves.
   procedure Set_Shifts
     (S          : in out State;
      Phase_One  : Boolean;
      Gap        : Tolerance_Value;
      Is_Changed : out Boolean)
   with Global => null
   is
      --  In phase one, the reduced cost of a basic variable that is beyond a
      --  bound is one in the proof. That of the others is zero but for
      --  rounding errors.
      function Is_Loose (I : Index) return Boolean is
        (Basic_At (S, I) <= S.Num_Vars
         and then not (Phase_One and then abs S.B_Cost (I) > 0.5))
      with Pre => I <= S.Num_Rows;

      V         : Variable;
      Objective : Number := 0.0;
      Missing   : Number := 0.0;
      Lost      : Number := 0.0;
      Allowed   : Number;
      Most      : Number;
   begin
      for I in 1 .. S.Num_Rows loop
         V := Basic_At (S, I);
         Missing := Plus
           (Missing, Excess (S.B_Value (I), S.B_Low (I), S.B_High (I)));
         if V <= S.Num_Vars then
            Objective := Plus_Product (Objective, S.Cost (V), S.B_Value (I));
         end if;
         if Is_Loose (I) then
            Lost := Plus (Lost, Loss_Of (S, V, S.B_Value (I)));
         end if;
      end loop;
      for J in 1 .. S.Num_Vars loop
         if S.Col_Place (J) /= Basic then
            Objective :=
              Plus_Product (Objective, S.Cost (J), Held_Value (S, J));
            Lost := Plus (Lost, Loss_Of (S, J, Held_Value (S, J)));
         end if;
      end loop;

      --  In phase one the proof shows that the bounds are missed by Missing in
      --  all. Half of what it can lose is for the tolerances and for the
      --  rounding errors that are not counted here.
      Allowed := 0.5 *
        (if Phase_One then Missing
         else Gap * Long_Float'Max (S.Cost_Scale, abs Objective));
      Is_Changed := False;
      if Lost > Allowed then
         --  The variables that lose no more than Most lose half of it at most
         --  in all.
         Most := 0.5 * Allowed / Long_Float (S.Num_Vars);
         for I in 1 .. S.Num_Rows loop
            if Is_Loose (I) then
               Set_Shift (S, Basic_At (S, I), S.B_Value (I), Most, Is_Changed);
            end if;
         end loop;
         for J in 1 .. S.Num_Vars loop
            if S.Col_Place (J) /= Basic then
               Set_Shift (S, J, Held_Value (S, J), Most, Is_Changed);
            end if;
         end loop;
      end if;
   end Set_Shifts;

   --  Column: the sum over the columns of the basis that is that of V
   procedure Set_Column (Model : Dense_Problem; S : in out State; V : Variable)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then V <= Num_All (S)
   is
   begin
      S.Column := [others => 0.0];
      if V > S.Num_Vars then
         S.Column (V - S.Num_Vars) := 1.0;
      else
         Add_Column (Model, S.F, V, 1.0, S.Column);
      end if;
      Solve_Entering (S.F, S.Column);
      List_Entries (S.Column, S.Column_List, S.Column_Size);
   end Set_Column;

   --  Row and Line: row R of the inverse of the basis, and its product with A
   procedure Set_Row (Model : Dense_Problem; S : in out State; R : Index)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then R <= S.Num_Rows
   is
   begin
      Solve_Row (S.F, R, S.Row);
      List_Entries (S.Row, S.Row_List, S.Row_Size);
      S.Line := [others => 0.0];
      Add_Rows (S.F, 1.0, S.Row, S.Line);
      List_Entries (S.Line, S.Line_List, S.Line_Size);
   end Set_Row;

   --  How fast V changes the value at that position of the basis
   function Rate_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then S.Row (V - S.Num_Vars) else S.Line (V))
   with Global => null, Pre => V <= Num_All (S);

   --  The same number in the column of V and in the row: the factors have
   --  become too inexact if the two differ.
   function Agree (Pivot, Rate : Number) return Boolean is
     (abs (Pivot - Rate) <= 1.0E-7 * (1.0 + abs Rate)
      and then abs Pivot >= Pivot_Floor and then abs Rate >= Pivot_Floor)
   with Global => null;

   --  V takes position R of the basis with this value; the variable there
   --  leaves for Where. Set_Column was for V, Set_Row for R.
   procedure Swap
     (S : in out State; R : Index; V : Variable; Value : Number; Where : Place)
   with
     Global => null,
     Pre    => R <= S.Num_Rows and then V <= Num_All (S)
   is
   begin
      Put (S, Basic_At (S, R), Where);
      Put (S, V, Basic);
      S.B_Var (R) := V;
      S.B_Value (R) := Value;
      S.B_Low (R) := Low_Of (S, V);
      S.B_High (R) := High_Of (S, V);
      Update (S.F, R, S.Column (R));
   end Swap;

   ---------------------
   -- The dual method --
   ---------------------

   --  Gives V another cost, for which its price is zero. Only for a variable
   --  X outside the basis: then no other price changes.
   procedure Shift_Cost (S : in out State; V : Variable; Done : out Boolean)
   with Global => null, Pre => V <= Num_All (S)
   is
   begin
      Done := V <= S.Num_Vars;
      if Done then
         S.Cost (V) := Clamp (S.Cost (V) - S.Col_Price (V));
         S.Col_Price (V) := 0.0;
      end if;
   end Shift_Cost;

   --  Gives the prices the right signs for the dual method: a variable goes
   --  to its other bound, or gets another cost if it has none. Is_Shifted:
   --  some costs are not those of the problem any more. Is_Dual: all prices
   --  have the right signs
   procedure Turn (S : in out State; Is_Dual, Is_Shifted : out Boolean)
   with Global => null
   is
      Price     : Number;
      Low, High : Number;
      Where     : Place;
      Done      : Boolean;
   begin
      Is_Dual := True;
      Is_Shifted := False;
      for V in 1 .. Num_All (S) loop
         Where := Place_Of (S, V);
         Low := Low_Of (S, V);
         High := High_Of (S, V);
         Price := Price_Of (S, V);
         if Where /= Basic and then Low < High then
            if Price < -Floor and then Where /= At_Upper then
               if Has_High (High) then
                  Put (S, V, At_Upper);
               else
                  Shift_Cost (S, V, Done);
                  Is_Dual := Is_Dual and then Done;
                  Is_Shifted := Is_Shifted or else Done;
               end if;
            elsif Price > Floor and then Where /= At_Lower then
               if Has_Low (Low) then
                  Put (S, V, At_Lower);
               else
                  Shift_Cost (S, V, Done);
                  Is_Dual := Is_Dual and then Done;
                  Is_Shifted := Is_Shifted or else Done;
               end if;
            end if;
         end if;
      end loop;
   end Turn;

   --  The position whose value is furthest beyond a bound, for its weight; 0
   --  if all are within them
   procedure Choose_Row
     (S         : State;
      Tolerance : Small_Number;
      R         : out Dimension;
      Is_Low    : out Boolean)
   with
     Global => null,
     Post   => R <= S.Num_Rows
   is
      Best  : Number := 0.0;
      Miss  : Number;
      Below : Boolean;
   begin
      R := 0;
      Is_Low := False;
      for I in 1 .. S.Num_Rows loop
         Miss := Clamp (S.B_Low (I) - S.B_Value (I));
         Below := Miss > 0.0;
         if not Below then
            Miss := Clamp (S.B_Value (I) - S.B_High (I));
         end if;
         if Miss > 0.0
           and then Miss > Margin
                             ((if Below then S.B_Low (I) else S.B_High (I)),
                              Tolerance)
         then
            Miss := Worth (Miss, S.Weight (I));
            if Miss > Best then
               Best := Miss;
               R := I;
               Is_Low := Below;
            end if;
         end if;
         pragma Loop_Invariant (R <= I);
      end loop;
   end Choose_Row;

   --  At this rate, the price of a variable comes to have the wrong sign.
   function Falls (Where : Place; Rate : Number) return Boolean is
     (case Where is
         when At_Lower          => Rate > Floor,
         when At_Upper          => Rate < -Floor,
         when At_Zero | Between => abs Rate > Floor,
         when Basic             => False)
   with Global => null;

   --  How far the price is from that
   function Price_Left (Where : Place; Price : Number) return Number is
     (case Where is
         when At_Lower => Larger (0.0, Price),
         when At_Upper => Larger (0.0, -Price),
         when others   => 0.0)
   with Global => null;

   --  The candidates, 1 .. Last: the variables that are not fixed and whose
   --  prices fall when the variable that leaves moves to its bound
   procedure List_Candidates
     (S : in out State; Is_Low : Boolean; Last : out Dimension)
   with
     Global => null,
     Post   => Last <= S.Num_Vars
   is
      M : constant Dimension := S.Num_Rows;
      N : constant Index := S.Num_Vars;
      subtype Sized_State is State (N, M);

      procedure Run (S : in out Sized_State; Last : out Dimension)
      with Inline_Always
      is
         Sign : constant Number := (if Is_Low then -1.0 else 1.0);
         Rate : Number;
         I, J : Index;
      begin
         Last := 0;
         for E in 1 .. Dimension'Min (S.Line_Size, N) loop
            J := Index'Min (S.Line_List (E), N);
            Rate := Sign * S.Line (J);
            if Falls (S.Col_Place (J), Rate)
              and then S.Col_Low (J) < S.Col_High (J) and then Last < N
            then
               Last := Last + 1;
               S.Candidate (Last) := J;
               S.Rate (Last) := abs Rate;
               S.Left (Last) := Price_Left (S.Col_Place (J), S.Col_Price (J));
            end if;
            pragma Loop_Invariant (Last <= N);
         end loop;
         for E in 1 .. Dimension'Min (S.Row_Size, M) loop
            I := Index'Min (S.Row_List (E), M);
            Rate := Sign * S.Row (I);
            if Falls (S.Row_Place (I), Rate)
              and then S.Row_Low (I) < S.Row_High (I) and then Last < N
            then
               Last := Last + 1;
               S.Candidate (Last) := N + I;
               S.Rate (Last) := abs Rate;
               S.Left (Last) :=
                 Price_Left (S.Row_Place (I), -S.Row_Price (I));
            end if;
            pragma Loop_Invariant (Last <= N);
         end loop;
      end Run;
   begin
      Run (S, Last);
   end List_Candidates;

   --  The variable Q that enters the basis, or 0. Those before it in the
   --  list, 1 .. Turned, go to their other bounds: their prices change their
   --  signs before that of Q is zero, and the variable that leaves still
   --  stays beyond its bound by then. Miss: how far it is beyond it now
   procedure Choose_Entering
     (S      : in out State;
      Is_Low : Boolean;
      Miss   : Number;
      Q      : out Natural;
      Turned : out Natural)
   with
     Global => null,
     Post   => Q <= Num_All (S) and then Turned <= S.Num_Vars
   is
      M : constant Dimension := S.Num_Rows;
      N : constant Index := S.Num_Vars;
      subtype Sized_State is State (N, M);

      procedure Run
        (S      : in out Sized_State;
         Last   : Dimension;
         Q      : out Natural;
         Turned : out Natural)
      with Inline_Always
      is
         First   : Dimension := 0;  --  how many were in the groups so far
         Rest    : Number := Miss;
         Longest : Number;
         Best    : Number;
         Rate    : Number;
         V       : Variable;
      begin
         Q := 0;
         Turned := 0;
         for Group in 1 .. Last loop
            pragma Loop_Invariant (First <= Last);
            pragma Loop_Invariant (Q <= N + M and then Turned <= Last);
            exit when First = Last;
            Longest := Limit;
            for K in First + 1 .. Last loop
               Longest := Smaller
                 (Longest, Ratio (Plus (S.Left (K), Floor), S.Rate (K)));
            end loop;
            Turned := First;
            Best := 0.0;
            for K in Turned + 1 .. Last loop
               Rate := S.Rate (K);
               --  Not Left <= Longest * Rate: where prices are large, that can
               --  be false for all of them because of rounding.
               if Ratio (S.Left (K), Rate) <= Longest then
                  V := Variable'Min (S.Candidate (K), N + M);
                  Rest := (if Width_Of (S, V) < Limit
                           then Clamp (Rest - Rate * Width_Of (S, V))
                           else -Limit);
                  if Rate > Best then
                     Best := Rate;
                     Q := V;
                  end if;
                  First := First + 1;
                  S.Candidate (K) := S.Candidate (First);
                  S.Rate (K) := S.Rate (First);
                  S.Left (K) := S.Left (First);
                  S.Candidate (First) := V;
               end if;
               pragma Loop_Invariant (First <= K);
               pragma Loop_Invariant (Q <= N + M);
            end loop;
            exit when Rest < 0.0;
         end loop;
      end Run;

      Last : Dimension;
   begin
      List_Candidates (S, Is_Low, Last);
      Run (S, Last, Q, Turned);
   end Choose_Entering;

   --  Moves the first Turned variables of the list to their other bounds.
   procedure Turn_Listed
     (Model : Dense_Problem; S : in out State; Turned : Natural)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then Turned <= S.Num_Vars
   is
      V     : Variable;
      Width : Number;
   begin
      S.Other := [others => 0.0];
      for K in 1 .. Turned loop
         V := Variable'Min (S.Candidate (K), Num_All (S));
         Width := Width_Of (S, V);
         if Place_Of (S, V) = At_Lower then
            Put (S, V, At_Upper);
            Width := -Width;
         else
            Put (S, V, At_Lower);
         end if;
         if V > S.Num_Vars then
            S.Other (V - S.Num_Vars) :=
              Clamp (S.Other (V - S.Num_Vars) + Width);
         else
            Add_Column (Model, S.F, V, Width, S.Other);
         end if;
      end loop;
      Solve (S.F, S.Other);
      for I in 1 .. S.Num_Rows loop
         S.B_Value (I) := Clamp (S.B_Value (I) + S.Other (I));
      end loop;
   end Turn_Listed;

   --  The prices after a change of that of the variable that leaves the
   --  basis by Fall. The one of Q becomes zero.
   procedure Change_Prices (S : in out State; Q : Variable; Fall : Number)
   with Global => null, Pre => Q <= Num_All (S)
   is
   begin
      if Fall /= 0.0 then
         Add_Listed (S.Line, S.Line_List, S.Line_Size, -Fall, S.Col_Price);
         Add_Listed (S.Row, S.Row_List, S.Row_Size, Fall, S.Row_Price);
      end if;
      if Q > S.Num_Vars then
         S.Row_Price (Q - S.Num_Vars) := 0.0;
      else
         S.Col_Price (Q) := 0.0;
      end if;
   end Change_Prices;

   --  The weights after a pivot with Row and Column in row R
   procedure Change_Weights (S : in out State; R : Index; Pivot : Number)
   with
     Global => null,
     Pre    => R <= S.Num_Rows and then abs Pivot >= Pivot_Floor
   is
      M : constant Dimension := S.Num_Rows;
      N : constant Index := S.Num_Vars;
      subtype Sized_State is State (N, M);

      function Own_Weight (S : Sized_State) return Number
      with Inline_Always
      is
         Sum : Number := 0.0;
         I   : Index;
      begin
         for E in 1 .. Dimension'Min (S.Row_Size, M) loop
            I := Index'Min (S.Row_List (E), M);
            Sum := Plus_Product (Sum, S.Row (I), S.Row (I));
         end loop;
         return Sum;
      end Own_Weight;

      procedure Run (S : in out Sized_State; Own : Number)
      with Inline_Always
      is
         Factor : Number;
         I      : Index;
      begin
         for E in 1 .. Dimension'Min (S.Column_Size, M) loop
            I := Index'Min (S.Column_List (E), M);
            Factor := Ratio (S.Column (I), Pivot);
            S.Weight (I) := Larger
              (Plus_Product
                 (S.Weight (I), Factor,
                  Clamp (Factor * Own - 2.0 * S.Other (I))),
               Least_Weight);
         end loop;
      end Run;

      Own : constant Number := Own_Weight (S);
   begin
      S.Other := S.Row;
      Solve (S.F, S.Other);
      Run (S, Own);
      S.Weight (R) := Larger (Least_Weight, Over_Square (Own, Pivot));
   end Change_Weights;

   --  New factors, and everything that follows from them
   procedure Renew (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S)
   is
   begin
      Refactor (Model, S);
      Set_Bounds (Model, S);
      Set_Basic_Costs (S);
      Set_Prices (Model, S, Phase_One => False);
      Set_Values (Model, S);
   end Renew;

   --  From a basis whose prices have the right signs. Each pivot takes one
   --  variable back to its bound and keeps the signs; when all are within
   --  their bounds, the point is an optimum (but for errors in the prices).
   --  Failed: it gets no further.
   procedure Run_Dual
     (Model          : Dense_Problem;
      S              : in out State;
      P              : in out Progress;
      Tolerance      : Small_Number;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then Count <= Max_Iterations,
     Post   => Count <= Max_Iterations and then P.Stage = P.Stage'Old
   is
      Idle_Limit  : constant Natural := Num_All (S);
      R           : Dimension;
      Q, Turned   : Natural;
      Is_Low      : Boolean;
      Pivot, Rate : Number;
      Fall, Step  : Number;
      Stop, Value : Number;
   begin
      loop
         pragma Loop_Invariant (Count <= Max_Iterations);
         pragma Loop_Invariant (P.Stage = P.Stage'Loop_Entry);
         pragma Loop_Variant (Increases => Count, Increases => P.Is_Sure);

         Choose_Row (S, Tolerance, R, Is_Low);
         if P.Idle > Idle_Limit then
            Ending := Failed;
            return;
         elsif R = 0 then
            Ending := Optimal;
            return;
         elsif Count = Max_Iterations then
            Ending := Stopped;
            return;
         end if;
         Set_Row (Model, S, R);
         Stop := (if Is_Low then S.B_Low (R) else S.B_High (R));
         Choose_Entering
           (S, Is_Low, abs Clamp (S.B_Value (R) - Stop), Q, Turned);
         if Q = 0 then
            --  No other variable can bring this one back to its bound.
            for I in 1 .. S.Num_Rows loop
               S.Row_Price (I) := (if Is_Low then -S.Row (I) else S.Row (I));
            end loop;
            Ending := Infeasible;
            return;
         end if;
         Set_Column (Model, S, Q);
         Rate := Rate_Of (S, Q);
         Pivot := S.Column (R);
         if not Agree (Pivot, Rate) then
            if P.Is_Sure then
               Ending := Failed;
               return;
            end if;
            Renew (Model, S);
            P.Is_Sure := True;
         else
            P.Is_Sure := False;
            P.Is_Fresh := False;
            Count := Count + 1;
            Fall := (if Price_Left (Place_Of (S, Q), Price_Of (S, Q)) > 0.0
                     then Ratio (Price_Of (S, Q), Rate) else 0.0);
            P.Idle := (if abs Fall > 1.0E-12 then 0
                       else Natural'Min (P.Idle, Idle_Limit) + 1);
            if Turned > 0 then
               Turn_Listed (Model, S, Turned);
            end if;
            Change_Prices (S, Q, Fall);
            Change_Weights (S, R, Pivot);
            Step := Ratio (Plus (S.B_Value (R), -Stop), Pivot);
            Value := Clamp (Held_Value (S, Q) + Step);
            Add_Listed
              (S.Column, S.Column_List, S.Column_Size, -Step, S.B_Value);
            Swap (S, R, Q, Value, (if Is_Low then At_Lower else At_Upper));
            if Is_Full (S.F) then
               Renew (Model, S);
            end if;
         end if;
      end loop;
   end Run_Dual;

   -----------------------
   -- The primal method --
   -----------------------

   --  The costs of the basic variables: how fast they get further from their
   --  bounds as long as one of them is beyond one (phase one), and then those
   --  of the problem. Other: how much each of them changes here
   procedure Set_Phase
     (S : in out State; Tolerance : Small_Number; Phase_One : out Boolean)
   with Global => null
   is
      Way : Number;
   begin
      S.Other := S.B_Cost;
      Phase_One := False;
      for I in 1 .. S.Num_Rows loop
         Way := Way_Out (S.B_Value (I), S.B_Low (I), S.B_High (I), Tolerance);
         S.B_Cost (I) := Plus (Way, Cost_Of (S, Basic_At (S, I), True));
         Phase_One := Phase_One or else Way /= 0.0;
      end loop;
      if not Phase_One then
         Set_Basic_Costs (S);
      end if;
      for I in 1 .. S.Num_Rows loop
         S.Other (I) := Clamp (S.B_Cost (I) - S.Other (I));
      end loop;
   end Set_Phase;

   --  The prices after the changes of the costs in Other
   procedure Add_Costs (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S)
   is
   begin
      if (for some Change of S.Other => Change /= 0.0) then
         Solve_Transposed (S.F, S.Other);
         for I in 1 .. S.Num_Rows loop
            S.Row_Price (I) := Clamp (S.Row_Price (I) + S.Other (I));
         end loop;
         Add_Rows (S.F, -1.0, S.Other, S.Col_Price);
      end if;
   end Add_Costs;

   --  A change of this variable improves the objective.
   function Helps
     (Where : Place; Low, High, Price : Number; Tolerance : Small_Number)
      return Boolean
   is
     (abs Price > Tolerance and then Low < High
      and then (case Where is
                   when At_Lower          => Price < 0.0,
                   when At_Upper          => Price > 0.0,
                   when At_Zero | Between => True,
                   when Basic             => False))
   with Global => null;

   --  The weights from the start, for the variables that are outside the basis
   --  now
   procedure Reset_Weights (S : in out State)
   with Global => null
   is
   begin
      S.Row_Weight := [others => 1.0];
      S.Col_Weight := [others => 1.0];
   end Reset_Weights;

   --  The weights after the pivot that brings Q into position R of the basis.
   --  They only grow; once one is large, all begin again.
   procedure Change_Devex (S : in out State; R : Index; Q : Variable)
   with
     Global => null,
     Pre    => R <= S.Num_Rows and then Q <= Num_All (S)
   is
      M : constant Dimension := S.Num_Rows;
      N : constant Index := S.Num_Vars;
      subtype Sized_State is State (N, M);

      Most    : constant := 1.0E7;
      Pivot   : constant Number := S.Column (R);
      V       : constant Variable := Basic_At (S, R);
      Own     : constant Number :=
        (if Q > S.Num_Vars then S.Row_Weight (Q - S.Num_Vars)
         else S.Col_Weight (Q));
      Largest : Number := 0.0;

      procedure Run (S : in out Sized_State; Largest : in out Number)
      with Inline_Always
      is
         I, J : Index;
      begin
         for E in 1 .. Dimension'Min (S.Line_Size, N) loop
            J := Index'Min (S.Line_List (E), N);
            S.Col_Weight (J) := Larger
              (S.Col_Weight (J), Weight_At (S.Line (J), Pivot, Own));
            Largest := Larger (Largest, S.Col_Weight (J));
         end loop;
         for E in 1 .. Dimension'Min (S.Row_Size, M) loop
            I := Index'Min (S.Row_List (E), M);
            S.Row_Weight (I) := Larger
              (S.Row_Weight (I), Weight_At (S.Row (I), Pivot, Own));
            Largest := Larger (Largest, S.Row_Weight (I));
         end loop;
      end Run;
   begin
      Run (S, Largest);
      if V > S.Num_Vars then
         S.Row_Weight (V - S.Num_Vars) :=
           Larger (1.0, Weight_At (1.0, Pivot, Own));
      else
         S.Col_Weight (V) := Larger (1.0, Weight_At (1.0, Pivot, Own));
      end if;
      if Largest > Most then
         Reset_Weights (S);
      end if;
   end Change_Devex;

   --  The variable that improves the objective most for its weight, or with
   --  Bland's rule the first one that improves it at all; 0 if none does
   procedure Choose_Column
     (S         : State;
      Bland     : Boolean;
      Tolerance : Small_Number;
      Q         : out Natural;
      Rises     : out Boolean)
   with
     Global => null,
     Post   => Q <= Num_All (S)
   is
      Best : Number := 0.0;
      Gain : Number;
   begin
      Q := 0;
      Rises := True;
      for J in 1 .. S.Num_Vars loop
         if Helps (S.Col_Place (J), S.Col_Low (J), S.Col_High (J),
                   S.Col_Price (J), Tolerance)
           and then (Q = 0 or else not Bland)
         then
            Gain := Worth (S.Col_Price (J), S.Col_Weight (J));
            if Q = 0 or else Gain > Best then
               Q := J;
               Rises := S.Col_Price (J) < 0.0;
               Best := Gain;
            end if;
         end if;
         pragma Loop_Invariant (Q <= J);
      end loop;
      for I in 1 .. S.Num_Rows loop
         if Helps (S.Row_Place (I), S.Row_Low (I), S.Row_High (I),
                   -S.Row_Price (I), Tolerance)
           and then (Q = 0 or else not Bland)
         then
            Gain := Worth (S.Row_Price (I), S.Row_Weight (I));
            if Q = 0 or else Gain > Best then
               Q := S.Num_Vars + I;
               Rises := -S.Row_Price (I) < 0.0;
               Best := Gain;
            end if;
         end if;
         pragma Loop_Invariant (Q <= S.Num_Vars + I);
      end loop;
   end Choose_Column;

   --  What stops the way of the values first: the basic variable at position
   --  R, at its bound Stop, or the one that moves, which has Room to its other
   --  bound (Turns), or nothing. Among the basic variables that stop it at
   --  almost the same step, the one that moves fastest is taken (Harris), or
   --  the first variable with Bland's rule.
   procedure Choose_Stop
     (S         : State;
      Bland     : Boolean;
      Tolerance : Small_Number;
      Room      : Number;
      R         : out Dimension;
      Turns     : out Boolean;
      Stop      : out Number;
      Step      : out Number)
   with
     Global => null,
     Post   => R <= S.Num_Rows
   is
      Longest : Number := Limit;
      Bound   : Number;
      Exact   : Number;
      Size    : Number := 0.0;
   begin
      R := 0;
      Stop := 0.0;
      Step := Limit;
      for I in 1 .. S.Num_Rows loop
         if abs S.B_Way (I) >= Pivot_Floor then
            Bound := Stop_Of
              (S.B_Value (I), S.B_Low (I), S.B_High (I), S.B_Way (I),
               Tolerance);
            if abs Bound < No_Bound then
               Longest := Smaller
                 (Longest,
                  Late_Step (S.B_Value (I), Bound, S.B_Way (I), Tolerance));
            end if;
         end if;
      end loop;
      Turns := Room <= Longest and then Room < Limit;
      if Turns then
         Step := Room;
         return;
      end if;
      for I in 1 .. S.Num_Rows loop
         if abs S.B_Way (I) >= Pivot_Floor then
            Bound := Stop_Of
              (S.B_Value (I), S.B_Low (I), S.B_High (I), S.B_Way (I),
               Tolerance);
            if abs Bound < No_Bound then
               Exact := Exact_Step (S.B_Value (I), Bound, S.B_Way (I));
               if Exact <= Longest
                 and then
                   (if Bland
                    then R = 0 or else S.B_Var (I) < S.B_Var (R)
                    else abs S.B_Way (I) > Size)
               then
                  R := I;
                  Stop := Bound;
                  Step := Larger (0.0, Exact);
                  Size := Larger (S.B_Way (I), -S.B_Way (I));
               end if;
            end if;
         end if;
         pragma Loop_Invariant (R <= I);
      end loop;
   end Choose_Stop;

   --  What the primal method does next: it ends, since nothing improves the
   --  objective or because it gets no further, looks at the prices again, or
   --  moves the variable P.Q.
   type Action is (Stop, Give_Up, Look_Again, Move);

   --  Chooses the variable that moves next by its price, in the phase that the
   --  values belong to.
   procedure Look_Around
     (Model     : Dense_Problem;
      S         : in out State;
      P         : in out Progress;
      Tolerance : Small_Number;
      Gap       : Tolerance_Value;
      First     : in out Vector;
      Next      : out Action)
   with
     Global => null,
     Pre    => Same_Size (Model, S)
       and then First'First = 1 and then First'Last = S.Num_Vars,
     Post   => P.Q <= Num_All (S) and then P.Stage = P.Stage'Old
       and then (Next = Move) = (P.Q > 0 and then Next /= Give_Up)
       and then P.Is_Fresh = P.Is_Fresh'Old
       and then P.Chances <= P.Chances'Old
       and then (if Next = Look_Again then P.Chances < P.Chances'Old)
   is
      Bland      : constant Boolean := P.Idle > Patience;
      Phase_One  : Boolean;
      Is_Changed : Boolean := False;
   begin
      P.Q := 0;
      Set_Phase (S, Tolerance, Phase_One);
      if Phase_One /= P.Was_One then
         --  The shifts were made for the costs of the other phase.
         S.Shift := [others => 0.0];
         Set_Phase (S, Tolerance, Phase_One);
      end if;
      if Phase_One and then not P.Was_One then
         if P.Returns = 0 then
            Next := Give_Up;
            return;
         end if;
         P.Returns := P.Returns - 1;
      end if;
      if P.Was_One and then not Phase_One then
         Show_Point (Model, S, First);
      end if;
      if P.Is_Priced and then Phase_One = P.Was_One then
         Add_Costs (Model, S);
      else
         Set_Prices (Model, S, Phase_One);
         P.Is_Exact := True;
      end if;
      P.Is_Priced := True;
      P.Was_One := Phase_One;
      Choose_Column (S, Bland, Floor, P.Q, P.Rises);
      if P.Q = 0 and then not P.Is_Exact then
         Set_Prices (Model, S, Phase_One);
         P.Is_Exact := True;
         Choose_Column (S, Bland, Floor, P.Q, P.Rises);
      end if;
      if P.Q = 0 and then P.Is_Fresh then
         Set_True_Prices (Model, S, Phase_One);
         if P.Chances > 0 then
            P.Chances := P.Chances - 1;
            Choose_Column (S, Bland, 0.0, P.Q, P.Rises);
            if P.Q = 0 then
               Set_Shifts (S, Phase_One, Gap, Is_Changed);
            end if;
         end if;
      end if;

      if Is_Changed then
         --  Once more, with these costs
         P.Is_Priced := False;
         Next := Look_Again;
      else
         Next := (if P.Q = 0 then Stop else Move);
      end if;
   end Look_Around;

   --  Moves the variable P.Q until something stops it: another variable takes
   --  its place outside the basis, or it gets to its other bound. Is_Endless
   --  if nothing does; then Row, Line and B_Way are the direction for Get_Ray.
   procedure Make_Move
     (Model      : Dense_Problem;
      S          : in out State;
      P          : in out Progress;
      Tolerance  : Small_Number;
      Is_Endless : out Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then P.Q in 1 .. Num_All (S),
     Post   => P.Q = 0 and then P.Stage = P.Stage'Old
   is
      Bland      : constant Boolean := P.Idle > Patience;
      Q          : constant Variable := P.Q;
      R          : Dimension;
      Turns      : Boolean;
      Stop, Step : Number;
      Value      : Number;
      Is_Sure    : Boolean;
   begin
      P.Q := 0;
      P.Is_Fresh := False;
      Set_Column (Model, S, Q);
      for I in 1 .. S.Num_Rows loop
         S.B_Way (I) := (if P.Rises then -S.Column (I) else S.Column (I));
      end loop;
      Choose_Stop
        (S, Bland, Tolerance, Width_Of (S, Q), R, Turns, Stop, Step);
      Is_Endless := R = 0 and then not Turns;
      if Is_Endless then
         S.Line := [others => 0.0];
         S.Row := [others => 0.0];
         if Q > S.Num_Vars then
            S.Row (Q - S.Num_Vars) := (if P.Rises then 1.0 else -1.0);
         else
            S.Line (Q) := (if P.Rises then 1.0 else -1.0);
         end if;
         return;
      end if;
      P.Idle :=
        (if Step > 1.0E-12 then 0 else Natural'Min (P.Idle, Patience) + 1);
      Value := Held_Value (S, Q);
      Add_Listed (S.B_Way, S.Column_List, S.Column_Size, Step, S.B_Value);
      P.Is_Exact := False;
      if R = 0 then
         Put (S, Q, (if P.Rises then At_Upper else At_Lower));
         return;
      end if;
      Set_Row (Model, S, R);
      Is_Sure := Agree (S.Column (R), Rate_Of (S, Q));
      Change_Prices (S, Q, Ratio (Price_Of (S, Q), S.Column (R)));
      Change_Devex (S, R, Q);
      Swap
        (S, R, Q, Clamp (Value + (if P.Rises then Step else -Step)),
         (if Stop = S.B_Low (R) then At_Lower else At_Upper));
      S.B_Cost (R) := Cost_Of (S, Q, P.Was_One);
      if Is_Full (S.F) or else not Is_Sure then
         Refactor (Model, S);
         Set_Bounds (Model, S);
         Set_Values (Model, S);
         P.Is_Fresh := True;
         P.Is_Priced := False;
      end if;
   end Make_Move;

   --  From any basis, in two phases
   procedure Run_Primal
     (Model          : Dense_Problem;
      S              : in out State;
      P              : in out Progress;
      Tolerance      : Small_Number;
      Gap            : Tolerance_Value;
      Max_Iterations : Natural;
      First          : in out Vector;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then Count <= Max_Iterations
       and then P.Q <= Num_All (S)
       and then First'First = 1 and then First'Last = S.Num_Vars,
     Post   => Count <= Max_Iterations and then P.Stage = P.Stage'Old
   is
      Next       : Action;
      Is_Endless : Boolean;
   begin
      loop
         pragma Loop_Invariant (Count <= Max_Iterations);
         pragma Loop_Invariant (P.Q <= Num_All (S));
         pragma Loop_Invariant (P.Stage = P.Stage'Loop_Entry);
         pragma Loop_Variant
           (Increases => Count, Decreases => P.Chances,
            Increases => P.Is_Fresh);

         Next := Move;
         if P.Q = 0 then
            Look_Around (Model, S, P, Tolerance, Gap, First, Next);
         end if;
         case Next is
            when Give_Up =>
               Ending := Failed;
               return;

            when Look_Again =>
               null;

            when Stop =>
               --  True only if the values are, too
               if P.Is_Fresh then
                  Ending := (if P.Was_One then Infeasible else Optimal);
                  return;
               end if;
               Set_Values (Model, S);
               P.Is_Fresh := True;

            when Move =>
               if Count = Max_Iterations then
                  Ending := Stopped;
                  return;
               end if;
               Count := Count + 1;
               Make_Move (Model, S, P, Tolerance, Is_Endless);
               if Is_Endless then
                  Ending := (if P.Was_One then Failed else Unbounded);
                  return;
               end if;
         end case;
      end loop;
   end Run_Primal;

   procedure Forget (S : in out State) is
   begin
      S.Now := (others => <>);
   end Forget;

   procedure Run
     (Model          : Dense_Problem;
      S              : in out State;
      Tolerance      : Small_Number;
      Gap            : Tolerance_Value;
      Use_Dual       : Boolean;
      Max_Iterations : Natural;
      First          : in out Vector;
      Count          : in out Natural;
      Ending         : out Outcome)
   is
      P       : Progress := S.Now;
      Is_Dual : Boolean := False;
   begin
      if P.Stage = At_Start then
         P := (others => <>);
         S.Shift := [others => 0.0];
         Set_Costs (Model, S);
         Set_Bounds (Model, S);
         if Use_Dual then
            Set_Basic_Costs (S);
            Set_Prices (Model, S, Phase_One => False);
            Turn (S, Is_Dual, P.Is_Shifted);
         end if;
         Set_Values (Model, S);
         if Is_Dual then
            P.Stage := In_Dual;
         end if;
      end if;

      Ending := Failed;
      if P.Stage = In_Dual then
         Run_Dual (Model, S, P, Tolerance, Max_Iterations, Count, Ending);
      end if;
      if Ending /= Stopped then
         if P.Is_Shifted then
            --  The values are within their bounds now, whatever the costs
            --  are. The primal method goes on from there with those of the
            --  problem.
            Set_Costs (Model, S);
            P.Is_Shifted := False;
         end if;
         if Ending /= Infeasible then
            if P.Stage /= In_Primal then
               Reset_Weights (S);
               P :=
                 (Stage    => In_Primal,
                  Is_Fresh => P.Is_Fresh,
                  Chances  => Num_All (S),
                  others   => <>);
            elsif P.Q > Num_All (S) then
               P.Q := 0;
            end if;
            Run_Primal
              (Model, S, P, Tolerance, Gap, Max_Iterations, First, Count,
               Ending);
         end if;
      end if;
      if Ending /= Stopped then
         P.Stage := At_Start;
      end if;
      S.Now := P;
   end Run;

   -------------
   -- Answers --
   -------------

   --  Row I of A times X
   function Row_Times
     (Model : Dense_Problem; F : Factors; I : Index; X : Vector)
      return Finite_Float
   with
     Global => null,
     Pre    => Same_Size (Model, F) and then I <= F.Num_Rows
       and then X'First = 1 and then X'Last = F.Num_Vars
   is
      Sum : Finite_Float := 0.0;
      J   : Index;
   begin
      for E in 1 .. Row_Length (F, I) loop
         J := Col_Of (F, F.Row_Col (I, E));
         Sum := Plus_Wide (Sum, Model.A (I, J), X (J));
      end loop;
      return Sum;
   end Row_Times;

   procedure Show_Point (Model : Dense_Problem; S : State; X : in out Vector)
   is
      V : Variable;
   begin
      for J in 1 .. S.Num_Vars loop
         X (J) := (case S.Col_Place (J) is
                      when At_Lower => Model.Lower (J),
                      when At_Upper => Model.Upper (J),
                      when others   => 0.0);
      end loop;
      for I in 1 .. S.Num_Rows loop
         V := Basic_At (S, I);
         if V <= S.Num_Vars then
            X (V) := Within_Bounds
              (Model, V, S.B_Value (I) * S.F.Col_Scale (V));
         end if;
      end loop;
   end Show_Point;

   --  Other: how far X is from the bounds at which the slacks outside the
   --  basis are. Largest: the largest size in it
   procedure Set_Misses
     (Model   : Dense_Problem;
      S       : in out State;
      X       : Vector;
      Largest : out Number)
   with
     Global => null,
     Pre    => Same_Size (Model, S)
       and then X'First = 1 and then X'Last = S.Num_Vars,
     Post   => Is_Stopped (S) = Is_Stopped (S)'Old
   is
   begin
      Largest := 0.0;
      for I in 1 .. S.Num_Rows loop
         S.Other (I) := 0.0;
         if S.Row_Place (I) /= Basic then
            S.Other (I) := Clamp
              (-Row_Times (Model, S.F, I, X) * S.F.Row_Scale (I)
               - Held (S.Row_Place (I), S.Row_Low (I), S.Row_High (I)));
            Largest := Larger (Largest, abs S.Other (I));
         end if;
      end loop;
   end Set_Misses;

   --  Two corrections make up for the errors of the factors.
   procedure Get_Point
     (Model : Dense_Problem; S : in out State; X : in out Vector)
   is
      Passes  : constant := 3;
      Largest : Number;
   begin
      for Pass in 1 .. Passes loop
         Show_Point (Model, S, X);
         exit when Pass = Passes;
         Set_Misses (Model, S, X, Largest);
         exit when Largest = 0.0;
         Solve (S.F, S.Other);
         for I in 1 .. S.Num_Rows loop
            S.B_Value (I) := Clamp (S.B_Value (I) + S.Other (I));
         end loop;
      end loop;
   end Get_Point;

   procedure Get_Multipliers (S : State; Factor : Number; Y : out Vector) is
   begin
      for K in Y'Range loop
         Y (K) := Plus_Wide
           (0.0, Clamp (S.Row_Price (K) * S.F.Row_Scale (K)), Factor);
      end loop;
   end Get_Multipliers;

   --  The direction that the rates of the basic variables belong to
   procedure Set_Ray (S : State; Ray : in out Vector)
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = S.Num_Vars
   is
      V : Variable;
   begin
      for J in 1 .. S.Num_Vars loop
         Ray (J) := S.Line (J) * S.F.Col_Scale (J);
      end loop;
      for I in 1 .. S.Num_Rows loop
         V := Basic_At (S, I);
         if V <= S.Num_Vars then
            Ray (V) := S.B_Way (I) * S.F.Col_Scale (V);
         end if;
      end loop;
   end Set_Ray;

   --  Other: what the direction changes in rows whose slacks are outside the
   --  basis, beyond the change of the slack itself in Row
   procedure Set_Ray_Misses
     (Model : Dense_Problem; S : in out State; Ray : Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, S)
       and then Ray'First = 1 and then Ray'Last = S.Num_Vars,
     Post   => Is_Stopped (S) = Is_Stopped (S)'Old
   is
   begin
      for I in 1 .. S.Num_Rows loop
         S.Other (I) :=
           (if S.Row_Place (I) = Basic then 0.0
            else Clamp
                   (-Row_Times (Model, S.F, I, Ray) * S.F.Row_Scale (I)
                    - S.Row (I)));
      end loop;
   end Set_Ray_Misses;

   procedure Get_Ray
     (Model : Dense_Problem; S : in out State; Ray : in out Vector)
   is
      Passes : constant := 3;
   begin
      for Pass in 1 .. Passes loop
         Set_Ray (S, Ray);
         exit when Pass = Passes;
         Set_Ray_Misses (Model, S, Ray);
         Solve (S.F, S.Other);
         for I in 1 .. S.Num_Rows loop
            S.B_Way (I) := Clamp (S.B_Way (I) + S.Other (I));
            if abs S.B_Way (I) <= 1.0E-13 then
               S.B_Way (I) := 0.0;
            end if;
         end loop;
      end loop;
      for J in Ray'Range loop
         if (Ray (J) < 0.0 and then Has_Lower (Model.Lower (J)))
           or else (Ray (J) > 0.0 and then Has_Upper (Model.Upper (J)))
         then
            Ray (J) := 0.0;
         end if;
      end loop;
   end Get_Ray;

end Optimization.Simplex;
