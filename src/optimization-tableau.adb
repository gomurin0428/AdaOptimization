pragma Ada_2022;

package body Optimization.Tableau
  with SPARK_Mode
is
   --  Most elements of a larger problem are zeros. Some of the sums below
   --  leave out the products with a zero, which change nothing. A pivot and
   --  Set_Prices do not: there the test costs more than it saves once T has
   --  filled up.

   -------------
   -- Scaling --
   -------------

   function Balance (Least, Greatest : Number) return Scale_Factor
   is
      P : Long_Float := 1.0;
   begin
      if Least = 0.0 or else Greatest = 0.0 then
         return 1.0;
      end if;
      for K in 1 .. 60 loop
         pragma Loop_Invariant (P in 2.0 ** (-31) .. 2.0 ** 31);
         if (P * Greatest) * (P * Least) > 2.0 and then P >= 2.0 ** (-30) then
            P := P * 0.5;
         elsif (P * Greatest) * (P * Least) < 0.5 and then P <= 2.0 ** 30 then
            P := P * 2.0;
         else
            exit;
         end if;
      end loop;
      return P;
   end Balance;

   procedure Scale_Rows (Model : Dense_Problem; D : in out Dictionary) is
      Least, Greatest, Size : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         Least := Limit;
         Greatest := 0.0;
         for J in 1 .. D.Num_Vars loop
            Size := abs Model.A (I, J) * D.Col_Scale (J);
            if Size > 0.0 then
               Least := Long_Float'Min (Least, Size);
               Greatest := Long_Float'Max (Greatest, Size);
            end if;
         end loop;
         D.Row_Scale (I) := Balance (Least, Greatest);
      end loop;
   end Scale_Rows;

   procedure Scale_Column
     (Model : Dense_Problem; D : in out Dictionary; J : Index)
   is
      Least    : Number := Limit;
      Greatest : Number := 0.0;
      Size     : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         Size := abs Model.A (I, J) * D.Row_Scale (I);
         if Size > 0.0 then
            Least := Long_Float'Min (Least, Size);
            Greatest := Long_Float'Max (Greatest, Size);
         end if;
      end loop;
      D.Col_Scale (J) := Balance (Least, Greatest);
   end Scale_Column;

   procedure Scale_Costs (Model : Dense_Problem; D : in out Dictionary) is
      Greatest : Number := 0.0;
   begin
      for J in 1 .. D.Num_Vars loop
         Greatest := Long_Float'Max
           (Greatest, abs Model.Cost (J) * D.Col_Scale (J));
      end loop;
      D.Cost_Scale := Balance (Greatest, Greatest);
   end Scale_Costs;

   procedure Set_Scales (Model : Dense_Problem; D : in out Dictionary) is
      Passes : constant := 2;
   begin
      D.Col_Scale := [others => 1.0];
      for Pass in 1 .. Passes loop
         Scale_Rows (Model, D);
         for J in 1 .. D.Num_Vars loop
            Scale_Column (Model, D, J);
         end loop;
      end loop;
      Scale_Costs (Model, D);
   end Set_Scales;

   procedure Set_Costs (Model : Dense_Problem; D : in out Dictionary) is
      Cost : Number;
   begin
      for J in 1 .. D.Num_Vars loop
         Cost := Model.Cost (J) * D.Col_Scale (J) * D.Cost_Scale;
         D.Cost (J) := (if Model.Sense = Minimize then Cost else -Cost);
         D.Cost_Size (J) := abs Cost;
         D.Cost_Sums (J) := 0.0;
      end loop;
   end Set_Costs;

   --------------------
   -- The dictionary --
   --------------------

   procedure Put (D : in out Dictionary; V : Variable; Where : Place)
   is
   begin
      if Is_Row (D, V) then
         D.Row_Place (V - D.Num_Vars) := Where;
      else
         D.Col_Place (V) := Where;
      end if;
   end Put;

   --  The basis of the rows: T = A
   procedure Reset (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D),
     Post   => Is_Dictionary (D)
   is
   begin
      for I in 1 .. D.Num_Rows loop
         for J in 1 .. D.Num_Vars loop
            D.T (I, J) :=
              Model.A (I, J) * D.Col_Scale (J) * D.Row_Scale (I);
         end loop;
         D.B_Var (I) := D.Num_Vars + I;
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              D.B_Var (K) <= D.Num_Vars + D.Num_Rows);
      end loop;
      for J in 1 .. D.Num_Vars loop
         D.N_Var (J) := J;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              D.N_Var (K) <= D.Num_Vars + D.Num_Rows);
      end loop;
      D.Pivots := 0;
      D.Is_Loaded := True;
   end Reset;

   procedure Start (Model : Dense_Problem; D : in out Dictionary) is
   begin
      Reset (Model, D);
      D.Col_Place := [others => At_Zero];
   end Start;

   procedure Exchange (D : in out Dictionary; R, Q : Index)
   is
      Inverse : constant Number := 1.0 / D.T (R, Q);
      Factor  : Number;
      V       : constant Variable := D.B_Var (R);
   begin
      for J in 1 .. D.Num_Vars loop
         D.T (R, J) := Clamp (-(D.T (R, J) * Inverse));
      end loop;
      D.T (R, Q) := Inverse;
      for I in 1 .. D.Num_Rows loop
         Factor := D.T (I, Q);
         if I /= R and then Factor /= 0.0 then
            D.T (I, Q) := 0.0;
            for J in 1 .. D.Num_Vars loop
               D.T (I, J) :=
                 Plus_Product (D.T (I, J), Factor, D.T (R, J));
            end loop;
         end if;
      end loop;
      Factor := D.Price (Q);
      D.Price (Q) := 0.0;
      if Factor /= 0.0 then
         for J in 1 .. D.Num_Vars loop
            D.Price (J) :=
              Plus_Product (D.Price (J), Factor, D.T (R, J));
         end loop;
      end if;
      D.B_Var (R) := D.N_Var (Q);
      D.N_Var (Q) := V;
      if D.Pivots < Natural'Last then
         D.Pivots := D.Pivots + 1;
      end if;
   end Exchange;

   procedure Refactor (Model : Dense_Problem; D : in out Dictionary)
   is
      R    : Dimension;
      Size : Number;
   begin
      Reset (Model, D);
      --  Column J holds variable J until that joins the basis.
      for J in 1 .. D.Num_Vars loop
         pragma Loop_Invariant (Is_Dictionary (D));
         if D.Col_Place (J) = Basic then
            R := 0;
            Size := Pivot_Floor;
            for I in 1 .. D.Num_Rows loop
               if Is_Row (D, D.B_Var (I))
                 and then Place_Of (D, D.B_Var (I)) /= Basic
                 and then abs D.T (I, J) >= Size
               then
                  R := I;
                  Size := abs D.T (I, J);
               end if;
               pragma Loop_Invariant (R <= I);
               pragma Loop_Invariant (Size >= Pivot_Floor);
               pragma Loop_Invariant
                 (if R /= 0 then abs D.T (R, J) >= Pivot_Floor);
            end loop;
            if R /= 0 then
               Exchange (D, R, J);
            end if;
         end if;
      end loop;
      D.Pivots := 0;
   end Refactor;

   procedure Keep_Values (D : in out Dictionary) is
      V : Variable;
   begin
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         if Is_Row (D, V) then
            D.Row_Value (V - D.Num_Vars) := D.N_Value (J);
         else
            D.Col_Value (V) := D.N_Value (J);
         end if;
      end loop;
   end Keep_Values;

   -------------------------------
   -- Values, bounds and prices --
   -------------------------------

   --  The bounds of variable V in the scaled problem

   function Low_Of
     (Model : Dense_Problem; D : Dictionary; V : Variable) return Number
   is
     (if Is_Row (D, V)
      then (if Has_Lower (Model.Row_Min (V - D.Num_Vars))
            then Model.Row_Min (V - D.Num_Vars)
                   * D.Row_Scale (V - D.Num_Vars)
            else -No_Bound)
      else (if Has_Lower (Model.Lower (V))
            then Model.Lower (V) / D.Col_Scale (V)
            else -No_Bound))
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then V <= D.Num_Vars + D.Num_Rows;

   function High_Of
     (Model : Dense_Problem; D : Dictionary; V : Variable) return Number
   is
     (if Is_Row (D, V)
      then (if Has_Upper (Model.Row_Max (V - D.Num_Vars))
            then Model.Row_Max (V - D.Num_Vars)
                   * D.Row_Scale (V - D.Num_Vars)
            else No_Bound)
      else (if Has_Upper (Model.Upper (V))
            then Model.Upper (V) / D.Col_Scale (V)
            else No_Bound))
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then V <= D.Num_Vars + D.Num_Rows;

   --  The value that Keep_Values found for V
   function Kept_Value (D : Dictionary; V : Variable) return Number is
     (if Is_Row (D, V) then D.Row_Value (V - D.Num_Vars) else D.Col_Value (V))
   with
     Global => null,
     Pre    => V <= D.Num_Vars + D.Num_Rows;

   --  The bound that is closer to zero. Far from it, the values of the basic
   --  variables would lose the digits that matter.
   function Nearer_Bound (Low, High : Number) return Place is
     (if Has_High (High) and then abs High < abs Low then At_Upper
      elsif Has_Low (Low) then At_Lower
      else At_Zero)
   with Global => null;

   procedure Set_Bounds (Model : Dense_Problem; D : in out Dictionary) is
      V         : Variable;
      Where     : Place;
      Low, High : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         pragma Loop_Invariant (Is_Dictionary (D));
         V := D.B_Var (I);
         D.B_Low (I) := Low_Of (Model, D, V);
         D.B_High (I) := High_Of (Model, D, V);
         Put (D, V, Basic);
      end loop;
      for J in 1 .. D.Num_Vars loop
         pragma Loop_Invariant (Is_Dictionary (D));
         V := D.N_Var (J);
         Low := Low_Of (Model, D, V);
         High := High_Of (Model, D, V);
         D.N_Low (J) := Low;
         D.N_High (J) := High;
         Where := Place_Of (D, V);
         if Where = Between and then Low < High then
            D.N_Value (J) := Long_Float'Max
              (Low, Long_Float'Min (High, Kept_Value (D, V)));
         else
            if not ((Where = At_Lower and then Has_Low (Low))
                    or else (Where = At_Upper and then Has_High (High)))
            then
               Where := Nearer_Bound (Low, High);
            end if;
            D.N_Value (J) :=
              (case Where is
                  when At_Lower => Low,
                  when At_Upper => High,
                  when others   => 0.0);
         end if;
         Put (D, V, Where);
      end loop;
   end Set_Bounds;

   procedure Set_Values (D : in out Dictionary)
   is
      Sum : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         Sum := 0.0;
         for J in 1 .. D.Num_Vars loop
            if D.N_Value (J) /= 0.0 then
               Sum := Plus_Product (Sum, D.T (I, J), D.N_Value (J));
            end if;
         end loop;
         D.B_Value (I) := Sum;
      end loop;
   end Set_Values;

   --  What a unit of V costs in the phase at hand. Set_Phase adds what it
   --  costs in phase one to be beyond a bound.
   function Cost_Of
     (D : Dictionary; V : Variable; Phase_One : Boolean) return Number
   is
     (if Is_Row (D, V) then 0.0
      else Clamp ((if Phase_One then 0.0 else D.Cost (V)) + D.Shift (V)))
   with Global => null;

   procedure Set_Phase
     (D : in out Dictionary; Tolerance : Small_Number; Phase_One : out Boolean)
   is
      Way : Number;
   begin
      Phase_One := False;
      for I in 1 .. D.Num_Rows loop
         if Has_Low (D.B_Low (I))
           and then D.B_Value (I)
                      < D.B_Low (I) - Margin (D.B_Low (I), Tolerance)
         then
            Way := -1.0;
         elsif Has_High (D.B_High (I))
           and then D.B_Value (I)
                      > D.B_High (I) + Margin (D.B_High (I), Tolerance)
         then
            Way := 1.0;
         else
            Way := 0.0;
         end if;
         D.B_Cost (I) := Clamp (Way + Cost_Of (D, D.B_Var (I), True));
         Phase_One := Phase_One or else Way /= 0.0;
      end loop;
      if not Phase_One then
         Set_Basic_Costs (D);
      end if;
   end Set_Phase;

   procedure Set_Basic_Costs (D : in out Dictionary) is
   begin
      for I in 1 .. D.Num_Rows loop
         D.B_Cost (I) := Cost_Of (D, D.B_Var (I), Phase_One => False);
      end loop;
   end Set_Basic_Costs;

   procedure Set_Prices (D : in out Dictionary; Phase_One : Boolean) is
      Factor : Number;
   begin
      for J in 1 .. D.Num_Vars loop
         D.Price (J) := Cost_Of (D, D.N_Var (J), Phase_One);
      end loop;
      for I in 1 .. D.Num_Rows loop
         Factor := D.B_Cost (I);
         if Factor /= 0.0 then
            for J in 1 .. D.Num_Vars loop
               D.Price (J) :=
                 Plus_Product (D.Price (J), Factor, D.T (I, J));
            end loop;
         end if;
      end loop;
   end Set_Prices;

   --  Col_Price, Col_Size and Col_Sums from the costs of the phase at hand
   --  alone, without the rows
   procedure Set_Column_Costs (D : in out Dictionary; Phase_One : Boolean)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D)
   is
      V : Variable;
   begin
      for J in 1 .. D.Num_Vars loop
         D.Col_Price (J) := Clamp
           (Cost_Of (D, J, Phase_One) / D.Col_Scale (J));
         D.Col_Size (J) :=
           (if Phase_One then abs D.Col_Price (J)
            else Clamp (D.Cost_Size (J) / D.Col_Scale (J)));
         D.Col_Sums (J) :=
           (if Phase_One then 0.0
            else Clamp (D.Cost_Sums (J) / D.Col_Scale (J)));
      end loop;
      if Phase_One then
         for I in 1 .. D.Num_Rows loop
            V := D.B_Var (I);
            if not Is_Row (D, V) then
               D.Col_Price (V) := Clamp (D.B_Cost (I) / D.Col_Scale (V));
               D.Col_Size (V) := abs D.Col_Price (V);
            end if;
         end loop;
      end if;
   end Set_Column_Costs;

   --  Takes Factor times row I of A away from Price. Size gets the sizes of
   --  these terms, and Sums also those of what is left each time.
   procedure Take_Row
     (Model             : Dense_Problem;
      I                 : Index;
      Factor            : Number;
      Price, Size, Sums : in out Number_Vector)
   with
     Global => null,
     Pre    => I <= Model.Num_Rows
       and then Price'First = 1 and then Price'Last = Model.Num_Vars
       and then Size'First = 1 and then Size'Last = Model.Num_Vars
       and then Sums'First = 1 and then Sums'Last = Model.Num_Vars
   is
      Term : Number;
   begin
      for J in 1 .. Model.Num_Vars loop
         if Model.A (I, J) /= 0.0 then
            Term := Clamp (Factor * Model.A (I, J));
            Price (J) := Clamp (Price (J) - Term);
            Size (J) := Clamp (Size (J) + abs Term);
            Sums (J) := Clamp (Sums (J) + (abs Term + abs Price (J)));
         end if;
      end loop;
   end Take_Row;

   --  Col_Price, Col_Size and Col_Sums for the costs of the phase at hand
   procedure Set_Column_Prices
     (Model : Dense_Problem; D : in out Dictionary; Phase_One : Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D),
     Post   => Is_Dictionary (D)
   is
      Factor : Number;
   begin
      Set_Column_Costs (D, Phase_One);
      for I in 1 .. D.Num_Rows loop
         Factor := Clamp (D.Row_Price (I) * D.Row_Scale (I));
         if Factor /= 0.0 then
            Take_Row (Model, I, Factor, D.Col_Price, D.Col_Size, D.Col_Sums);
         end if;
      end loop;
      for J in 1 .. D.Num_Vars loop
         D.Col_Price (J) := Clamp (D.Col_Price (J) * D.Col_Scale (J));
         D.Col_Size (J) := Clamp (D.Col_Size (J) * D.Col_Scale (J));
         D.Col_Sums (J) := Clamp (D.Col_Sums (J) * D.Col_Scale (J));
      end loop;
   end Set_Column_Prices;

   procedure Set_Row_Prices
     (Model : Dense_Problem; D : in out Dictionary; Phase_One : Boolean)
   is
      Passes     : constant := 2;
      V          : Variable;
      Left, Size : Number;
   begin
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         if Is_Row (D, V) then
            D.Row_Price (V - D.Num_Vars) :=
              (if D.Row_Place (V - D.Num_Vars) = Between then 0.0
               else D.Price (J));
         end if;
      end loop;
      for I in 1 .. D.Num_Rows loop
         V := D.B_Var (I);
         if Is_Row (D, V) then
            D.Row_Price (V - D.Num_Vars) := -D.B_Cost (I);
         end if;
      end loop;

      for Pass in 1 .. Passes loop
         Set_Column_Prices (Model, D, Phase_One);
         D.Price := [others => 0.0];
         D.Noise := [others => 0.0];
         for I in 1 .. D.Num_Rows loop
            V := D.B_Var (I);
            if not Is_Row (D, V) then
               Left := D.Col_Price (V);
               Size := D.Col_Size (V);
               if Pass = Passes and then abs Left <= Col_Noise * Size then
                  --  Just a rounding error of its own terms, but it may be
                  --  more than all the terms of another variable.
                  Left := 0.0;
                  Size := 0.0;
               end if;
               for J in 1 .. D.Num_Vars loop
                  if D.T (I, J) /= 0.0 then
                     D.Price (J) :=
                       Plus_Product (D.Price (J), Left, D.T (I, J));
                     D.Noise (J) :=
                       Plus_Product (D.Noise (J), Size, abs D.T (I, J));
                  end if;
               end loop;
            end if;
         end loop;
         for J in 1 .. D.Num_Vars loop
            V := D.N_Var (J);
            if Is_Row (D, V)
              and then D.Row_Place (V - D.Num_Vars) /= Between
            then
               Left := Clamp (D.Row_Price (V - D.Num_Vars) + D.Price (J));
               D.Row_Price (V - D.Num_Vars) :=
                 (if abs Left > Row_Noise * D.Noise (J) then Left else 0.0);
            end if;
         end loop;
      end loop;
   end Set_Row_Prices;

   procedure Set_True_Prices
     (Model : Dense_Problem; D : in out Dictionary; Phase_One : Boolean)
   is
      V : Variable;
   begin
      Set_Column_Prices (Model, D, Phase_One);
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         D.Price (J) :=
           (if Is_Row (D, V) then D.Row_Price (V - D.Num_Vars)
            elsif abs D.Col_Price (V) > Col_Noise * D.Col_Size (V)
            then D.Col_Price (V)
            else 0.0);
      end loop;
   end Set_True_Prices;

   ------------
   -- Shifts --
   ------------

   function Shift_For
     (Old, Price, Error, Zero, X, Low, High, Most : Number) return Number
   is
      --  Twice as much as the method and the rounding errors of the proof
      --  together can take away from it
      Size : constant Number := Clamp (2.0 * (Zero + Error));

      If_More : constant Number := Loss (Size, Error, X, Low, High);
      If_Less : constant Number := Loss (-Size, Error, X, Low, High);
   begin
      if Size = 0.0 or else abs Old >= 0.5 * Size
        or else Long_Float'Max (Loss (Zero, Error, X, Low, High),
                                Loss (-Zero, Error, X, Low, High)) <= Most
        or else Long_Float'Min (If_More, If_Less)
          > Long_Float'Max (Most, Loss (Price, Error, X, Low, High))
      then
         return Old;
      else
         return (if If_More <= If_Less then -Size else Size);
      end if;
   end Shift_For;

   --  The reduced cost of the variable X (V) for the costs of the problem
   function Own_Price (D : Dictionary; V : Index) return Number is
     (Clamp (D.Col_Price (V) - D.Shift (V)))
   with
     Global => null,
     Pre    => V <= D.Num_Vars;

   --  What the proof loses on the variable X (V) with the value X
   function Loss_Of
     (D : Dictionary; V : Index; X, Low, High : Number) return Number
   is
     (Loss (Own_Price (D, V), Price_Error (D.Col_Sums (V)), X, Low, High))
   with
     Global => null,
     Pre    => V <= D.Num_Vars;

   procedure Set_Shift
     (D                  : in out Dictionary;
      V                  : Index;
      X, Low, High, Most : Number;
      Zero               : Small_Number;
      Is_Changed         : in out Boolean)
   with
     Global => null,
     Pre    => V <= D.Num_Vars and then Is_Dictionary (D),
     Post   => Is_Dictionary (D)
   is
      Shift : constant Number := Shift_For
        (D.Shift (V), Own_Price (D, V), Price_Error (D.Col_Sums (V)),
         Long_Float'Max (Zero, Col_Noise * D.Col_Size (V)),
         X, Low, High, Most);
   begin
      if Shift /= D.Shift (V) then
         D.Shift (V) := Shift;
         Is_Changed := True;
      end if;
   end Set_Shift;

   procedure Set_Shifts
     (D          : in out Dictionary;
      Phase_One  : Boolean;
      Gap        : Tolerance_Value;
      Objective  : Number;
      Zero       : Small_Number;
      Is_Changed : out Boolean)
   is
      --  The reduced cost of the variable of row I in the proof is zero but
      --  for rounding errors. In phase one, it is one if the variable is
      --  beyond a bound.
      function Is_Loose (I : Index) return Boolean is
        (not Is_Row (D, D.B_Var (I))
         and then not (Phase_One and then D.B_Cost (I) /= 0.0))
      with Pre => I <= D.Num_Rows;

      V       : Variable;
      Missing : Number := 0.0;
      Lost    : Number := 0.0;
      Allowed : Number;
      Most    : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         V := D.B_Var (I);
         Missing := Clamp
           (Missing + Excess (D.B_Value (I), D.B_Low (I), D.B_High (I)));
         if Is_Loose (I) then
            Lost := Clamp
              (Lost
               + Loss_Of (D, V, D.B_Value (I), D.B_Low (I), D.B_High (I)));
         end if;
      end loop;
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         if not Is_Row (D, V) then
            Lost := Clamp
              (Lost
               + Loss_Of (D, V, D.N_Value (J), D.N_Low (J), D.N_High (J)));
         end if;
      end loop;

      --  In phase one the proof shows that the bounds are missed by Missing in
      --  all. Half of what it can lose is for the tolerances and for the
      --  rounding errors that are not counted here.
      Allowed := 0.5 *
        (if Phase_One then Missing
         else Gap * Long_Float'Max (D.Cost_Scale, abs Objective));
      Is_Changed := False;
      if Lost > Allowed then
         --  The variables that lose no more than Most lose half of it at most
         --  in all.
         Most := 0.5 * Allowed / Long_Float (D.Num_Vars);
         for I in 1 .. D.Num_Rows loop
            pragma Loop_Invariant (Is_Dictionary (D));
            if Is_Loose (I) then
               Set_Shift
                 (D, D.B_Var (I), D.B_Value (I), D.B_Low (I), D.B_High (I),
                  Most, Zero, Is_Changed);
            end if;
         end loop;
         for J in 1 .. D.Num_Vars loop
            pragma Loop_Invariant (Is_Dictionary (D));
            V := D.N_Var (J);
            if not Is_Row (D, V) then
               Set_Shift
                 (D, V, D.N_Value (J), D.N_Low (J), D.N_High (J), Most, Zero,
                  Is_Changed);
            end if;
         end loop;
      end if;
   end Set_Shifts;

   -----------
   -- Steps --
   -----------

   procedure Choose_Column
     (D         : Dictionary;
      Bland     : Boolean;
      Tolerance : Small_Number;
      Q         : out Dimension;
      Rises     : out Boolean)
   is
      Best   : Number := Tolerance;
      Usable : Boolean;
   begin
      Q := 0;
      Rises := True;
      for J in 1 .. D.Num_Vars loop
         Usable := abs D.Price (J) > Tolerance
           and then D.N_Low (J) < D.N_High (J)
           and then
             (case Place_Of (D, D.N_Var (J)) is
                when At_Lower          => D.Price (J) < 0.0,
                when At_Upper          => D.Price (J) > 0.0,
                when At_Zero | Between => True,
                when Basic             => False);
         if Usable
           and then
             (if Bland then Q = 0 or else D.N_Var (J) < D.N_Var (Q)
              else abs D.Price (J) > Best)
         then
            Q := J;
            Rises := D.Price (J) < 0.0;
            Best := abs D.Price (J);
         end if;
         pragma Loop_Invariant (Q <= J);
      end loop;
   end Choose_Column;

   --  Longest is the least of the late steps of the rows. Those of the columns
   --  make no difference: Choose_Stop prefers a column whose own step is not
   --  longer than this, and among such columns the one with the least step.
   procedure Get_Longest
     (D : Dictionary; Tolerance : Small_Number; Longest : out Number)
   with
     Global => null,
     Pre    => Is_Dictionary (D)
   is
      Stop : Number;
   begin
      Longest := Limit;
      for I in 1 .. D.Num_Rows loop
         if abs D.B_Way (I) >= Pivot_Floor then
            Stop := Stop_Of
              (D.B_Value (I), D.B_Low (I), D.B_High (I), D.B_Way (I),
               Tolerance);
            if abs Stop < No_Bound then
               Longest := Long_Float'Min
                 (Longest,
                  Late_Step (D.B_Value (I), Stop, D.B_Way (I), Tolerance));
            end if;
         end if;
      end loop;
   end Get_Longest;

   procedure Choose_Stop
     (D         : Dictionary;
      Bland     : Boolean;
      Tolerance : Small_Number;
      R, K      : out Dimension;
      Stop      : out Number;
      Step      : out Number)
   is
      Longest : Number;
      Bound   : Number;
      Ratio   : Number;
      Size    : Number := 0.0;
   begin
      R := 0;
      K := 0;
      Stop := 0.0;
      Step := Limit;
      Get_Longest (D, Tolerance, Longest);
      for J in 1 .. D.Num_Vars loop
         if abs D.N_Way (J) >= Pivot_Floor then
            Bound := Stop_Of
              (D.N_Value (J), D.N_Low (J), D.N_High (J), D.N_Way (J),
               Tolerance);
            if abs Bound < No_Bound then
               Ratio := Exact_Step (D.N_Value (J), Bound, D.N_Way (J));
               if Ratio <= Longest and then Ratio < Step then
                  K := J;
                  Stop := Bound;
                  Step := Long_Float'Max (0.0, Ratio);
               end if;
            end if;
         end if;
         pragma Loop_Invariant (K <= J);
      end loop;
      if K /= 0 then
         return;
      end if;
      for I in 1 .. D.Num_Rows loop
         if abs D.B_Way (I) >= Pivot_Floor then
            Bound := Stop_Of
              (D.B_Value (I), D.B_Low (I), D.B_High (I), D.B_Way (I),
               Tolerance);
            if abs Bound < No_Bound then
               Ratio := Exact_Step (D.B_Value (I), Bound, D.B_Way (I));
               if Ratio <= Longest
                 and then
                   (if Bland
                    then R = 0 or else D.B_Var (I) < D.B_Var (R)
                    else abs D.B_Way (I) > Size)
               then
                  R := I;
                  Stop := Bound;
                  Step := Long_Float'Max (0.0, Ratio);
                  Size := abs D.B_Way (I);
               end if;
            end if;
         end if;
         pragma Loop_Invariant (R <= I);
         pragma Loop_Invariant
           (if R /= 0 then abs D.B_Way (R) >= Pivot_Floor);
      end loop;
   end Choose_Stop;

   procedure Set_Basic_Way (D : in out Dictionary) is
      Sum : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         Sum := 0.0;
         for J in 1 .. D.Num_Vars loop
            if D.N_Way (J) /= 0.0 then
               Sum := Plus_Product (Sum, D.T (I, J), D.N_Way (J));
            end if;
         end loop;
         D.B_Way (I) := Sum;
      end loop;
   end Set_Basic_Way;

   procedure Advance (D : in out Dictionary; Step : Number) is
   begin
      for I in 1 .. D.Num_Rows loop
         D.B_Value (I) := Plus_Product (D.B_Value (I), D.B_Way (I), Step);
      end loop;
      for J in 1 .. D.Num_Vars loop
         D.N_Value (J) := Plus_Product (D.N_Value (J), D.N_Way (J), Step);
      end loop;
   end Advance;

   procedure Stop_Column (D : in out Dictionary; K : Index; Stop : Number) is
   begin
      D.N_Value (K) := Stop;
      Put (D, D.N_Var (K),
           (if Stop = D.N_Low (K) then At_Lower else At_Upper));
   end Stop_Column;

   procedure Swap (D : in out Dictionary; R, Q : Index; Stop : Number) is
      Value : constant Number := D.N_Value (Q);
      Low   : constant Number := D.N_Low (Q);
      High  : constant Number := D.N_High (Q);
   begin
      Exchange (D, R, Q);
      Put (D, D.B_Var (R), Basic);
      Put (D, D.N_Var (Q),
           (if Stop = D.B_Low (R) then At_Lower else At_Upper));
      D.N_Value (Q) := Stop;
      D.N_Low (Q) := D.B_Low (R);
      D.N_High (Q) := D.B_High (R);
      D.B_Value (R) := Value;
      D.B_Low (R) := Low;
      D.B_High (R) := High;
   end Swap;

   ------------------------
   -- The simplex method --
   ------------------------

   --  The way on which the variable of column Q alone changes
   procedure Set_Way (D : in out Dictionary; Q : Index; Rises : Boolean)
   with
     Global => null,
     Pre    => Q <= D.Num_Vars and then Is_Dictionary (D),
     Post   => Is_Dictionary (D)
       and then (for all I in 1 .. D.Num_Rows =>
                   abs D.B_Way (I) = abs D.T (I, Q))
   is
   begin
      D.N_Way := [others => 0.0];
      D.N_Way (Q) := (if Rises then 1.0 else -1.0);
      for I in 1 .. D.Num_Rows loop
         D.B_Way (I) := (if Rises then D.T (I, Q) else -D.T (I, Q));
         pragma Loop_Invariant
           (for all H in 1 .. I => abs D.B_Way (H) = abs D.T (H, Q));
      end loop;
   end Set_Way;

   function Objective_Of (D : Dictionary) return Number
   with
     Global => null,
     Pre    => Is_Dictionary (D)
   is
      Sum : Number := 0.0;
   begin
      for I in 1 .. D.Num_Rows loop
         if not Is_Row (D, D.B_Var (I)) then
            Sum := Plus_Product (Sum, D.Cost (D.B_Var (I)), D.B_Value (I));
         end if;
      end loop;
      for J in 1 .. D.Num_Vars loop
         if not Is_Row (D, D.N_Var (J)) then
            Sum := Plus_Product (Sum, D.Cost (D.N_Var (J)), D.N_Value (J));
         end if;
      end loop;
      return Sum;
   end Objective_Of;

   --  Chooses the column that moves next by its price, in the phase that the
   --  values belong to: P.Q is 0 if there is none. Has_Failed if the method
   --  gets no further. Is_Changed: Set_Shifts has changed the costs, and the
   --  search has to start again with these.
   procedure Look_Around
     (Model      : Dense_Problem;
      D          : in out Dictionary;
      P          : in out Progress;
      Tolerance  : Small_Number;
      Gap        : Tolerance_Value;
      Has_Failed : out Boolean;
      Is_Changed : out Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D),
     Post   => Is_Dictionary (D) and then P.Q <= D.Num_Vars
       and then P.Is_Fresh = P.Is_Fresh'Old
       and then P.Chances <= P.Chances'Old
       and then (if Is_Changed then P.Q = 0 and then P.Chances < P.Chances'Old)
   is
      --  Prices up to this size wait for those from A itself to tell whether
      --  they are more than rounding errors.
      Floor     : constant := 1.0E-9;

      Bland     : constant Boolean := P.Idle > Patience;
      Phase_One : Boolean;
   begin
      P.Q := 0;
      Has_Failed := False;
      Is_Changed := False;
      Set_Phase (D, Tolerance, Phase_One);
      if P.Has_Shifts and then Phase_One /= P.Was_One then
         --  They were made for the costs of the other phase.
         D.Shift := [others => 0.0];
         P.Has_Shifts := False;
         Set_Phase (D, Tolerance, Phase_One);
      end if;
      if Phase_One and then not P.Was_One then
         if P.Returns = 0 then
            Has_Failed := True;
            return;
         end if;
         P.Returns := P.Returns - 1;
      end if;
      if Phase_One or else P.Was_One or else P.Is_Fresh then
         Set_Prices (D, Phase_One);
      end if;
      P.Was_One := Phase_One;
      Choose_Column (D, Bland, Floor, P.Q, P.Rises);
      if P.Q = 0 and then P.Is_Fresh then
         Set_Row_Prices (Model, D, Phase_One);
         Set_True_Prices (Model, D, Phase_One);
         if P.Chances > 0 then
            P.Chances := P.Chances - 1;
            Choose_Column (D, Bland, 0.0, P.Q, P.Rises);
            if P.Q = 0 then
               Set_Shifts
                 (D, Phase_One, Gap, Objective_Of (D), 0.0, Is_Changed);
               P.Has_Shifts := P.Has_Shifts or else Is_Changed;
            end if;
         end if;
      end if;
   end Look_Around;

   --  Moves the variable of column P.Q until something stops it: another
   --  variable takes its place outside the basis, or it gets to its other
   --  bound. Is_Endless if nothing does.
   procedure Make_Move
     (Model      : Dense_Problem;
      D          : in out Dictionary;
      P          : in out Progress;
      Tolerance  : Small_Number;
      Is_Endless : out Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then P.Q in 1 .. D.Num_Vars,
     Post   => Is_Dictionary (D) and then P.Q = 0
   is
      Q          : constant Index := P.Q;
      R, K       : Dimension;
      Stop, Step : Number;
   begin
      P.Q := 0;
      P.Is_Fresh := False;
      Set_Way (D, Q, P.Rises);
      Choose_Stop (D, P.Idle > Patience, Tolerance, R, K, Stop, Step);
      Is_Endless := R = 0 and then K = 0;
      if Is_Endless then
         return;
      end if;
      P.Idle :=
        (if Step > 1.0E-12 then 0 else Natural'Min (P.Idle, Patience) + 1);
      Advance (D, Step);
      if R = 0 then
         Stop_Column (D, K, Stop);
      else
         Swap (D, R, Q, Stop);
      end if;
      if D.Pivots >= Refresh_Interval (D) then
         Refactor (Model, D);
         Set_Bounds (Model, D);
         Set_Values (D);
         P.Is_Fresh := True;
      end if;
   end Make_Move;

   --  Run from where P says
   procedure Go_On
     (Model          : Dense_Problem;
      D              : in out Dictionary;
      P              : in out Progress;
      Tolerance      : Small_Number;
      Gap            : Tolerance_Value;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then P.Q <= D.Num_Vars and then Count <= Max_Iterations,
     Post   => Is_Dictionary (D) and then Count <= Max_Iterations
   is
      Has_Failed : Boolean;
      Is_Changed : Boolean;
      Is_Endless : Boolean;
   begin
      loop
         pragma Loop_Invariant (Is_Dictionary (D));
         pragma Loop_Invariant (P.Q <= D.Num_Vars);
         pragma Loop_Invariant (Count <= Max_Iterations);
         pragma Loop_Variant
           (Increases => Count, Decreases => P.Chances,
            Increases => P.Is_Fresh);

         Is_Changed := False;
         if P.Q = 0 then
            Look_Around
              (Model, D, P, Tolerance, Gap, Has_Failed, Is_Changed);
            if Has_Failed then
               Ending := Failed;
               return;
            end if;
         end if;

         if Is_Changed then
            null;  --  Once more, with these costs
         elsif P.Q = 0 then
            --  Nothing lowers the cost; true only if the values are, too.
            if P.Is_Fresh then
               Ending := (if P.Was_One then Infeasible else Optimal);
               return;
            end if;
            Set_Values (D);
            P.Is_Fresh := True;
         elsif Count = Max_Iterations then
            Ending := Stopped;
            return;
         else
            Count := Count + 1;
            Make_Move (Model, D, P, Tolerance, Is_Endless);
            if Is_Endless then
               Ending := (if P.Was_One then Failed else Unbounded);
               return;
            end if;
         end if;
      end loop;
   end Go_On;

   procedure Run
     (Model          : Dense_Problem;
      D              : in out Dictionary;
      Tolerance      : Small_Number;
      Gap            : Tolerance_Value;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   is
      P : Progress := D.Now;
   begin
      if not P.Is_Stopped then
         P := (Chances => D.Num_Vars + D.Num_Rows, others => <>);
         D.Shift := [others => 0.0];
         Set_Bounds (Model, D);
         Set_Values (D);
      elsif P.Q > D.Num_Vars then
         P.Q := 0;
      end if;
      Go_On
        (Model, D, P, Tolerance, Gap, Max_Iterations, Count, Ending);
      P.Is_Stopped := Ending = Stopped;
      D.Now := P;
   end Run;

   -------------
   -- Answers --
   -------------

   procedure Clear
     (Answer     : out Solution;
      Status     : Solve_Status;
      Iterations : Natural)
   is
   begin
      Answer.Status := Status;
      Answer.Iterations := Iterations;
      Answer.Objective := 0.0;
      Answer.Dual_Bound := 0.0;
      Answer.X := [others => 0.0];
      Answer.Row_Dual := [others => 0.0];
      Answer.Farkas := [others => 0.0];
      Answer.Ray := [others => 0.0];
   end Clear;

   function Within_Bounds
     (Model : Dense_Problem; V : Index; X : Finite_Float) return Finite_Float
   is
     (if Has_Lower (Model.Lower (V)) and then X < Model.Lower (V)
      then Model.Lower (V)
      elsif Has_Upper (Model.Upper (V)) and then X > Model.Upper (V)
      then Model.Upper (V)
      else X)
   with
     Global => null,
     Pre    => V <= Model.Num_Vars;

   procedure Show_Point
     (Model : Dense_Problem; D : Dictionary; X : in out Vector)
   is
      V : Variable;
   begin
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         if not Is_Row (D, V) then
            X (V) :=
              (case D.Col_Place (V) is
                 when At_Lower        => Model.Lower (V),
                 when At_Upper        => Model.Upper (V),
                 when At_Zero | Basic => 0.0,
                 when Between         => Within_Bounds
                   (Model, V, D.N_Value (J) * D.Col_Scale (V)));
         end if;
      end loop;
      for I in 1 .. D.Num_Rows loop
         V := D.B_Var (I);
         if not Is_Row (D, V) then
            X (V) := Within_Bounds
              (Model, V, D.B_Value (I) * D.Col_Scale (V));
         end if;
      end loop;
   end Show_Point;

   procedure Get_Point
     (Model : Dense_Problem; D : in out Dictionary; X : in out Vector)
   is
      Passes : constant := 3;
      Sum    : Finite_Float;
      V      : Variable;
      Moved  : Number;
   begin
      for Pass in 1 .. Passes loop
         pragma Loop_Invariant (Is_Dictionary (D));
         Show_Point (Model, D, X);
         exit when Pass = Passes;

         for J in 1 .. D.Num_Vars loop
            V := D.N_Var (J);
            D.Price (J) := 0.0;
            if Is_Row (D, V) then
               Sum := 0.0;
               for K in 1 .. D.Num_Vars loop
                  if Model.A (V - D.Num_Vars, K) /= 0.0 then
                     Sum := Plus_Wide
                       (Sum, Model.A (V - D.Num_Vars, K), X (K));
                  end if;
               end loop;
               D.Price (J) := Clamp
                 (D.N_Value (J)
                    - Sum * D.Row_Scale (V - D.Num_Vars));
            end if;
         end loop;
         for I in 1 .. D.Num_Rows loop
            Moved := 0.0;
            for J in 1 .. D.Num_Vars loop
               if D.Price (J) /= 0.0 then
                  Moved := Plus_Product (Moved, D.T (I, J), D.Price (J));
               end if;
            end loop;
            D.B_Value (I) := Clamp (D.B_Value (I) + Moved);
         end loop;
      end loop;
   end Get_Point;

   procedure Get_Multipliers
     (D : Dictionary; Factor : Number; Y : out Vector)
   is
   begin
      for K in Y'Range loop
         Y (K) := Plus_Wide
           (0.0, Clamp (D.Row_Price (K) * D.Row_Scale (K)), Factor);
      end loop;
   end Get_Multipliers;

   --  The ways of the values, for those that are variables X
   procedure Copy_Way (D : Dictionary; Ray : in out Vector)
   with
     Global => null,
     Pre    => Ray'First = 1 and then Ray'Last = D.Num_Vars;

   --  Price: by how much the rows outside the basis miss their way if X goes
   --  along Ray. Noise: the sizes of the terms of that.
   procedure Set_Misses
     (Model : Dense_Problem; D : in out Dictionary; Ray : Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   => Is_Dictionary (D);

   --  The ways of the basic values that make up for Price
   procedure Correct_Basic_Way (D : in out Dictionary)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   procedure Copy_Way (D : Dictionary; Ray : in out Vector) is
      V : Variable;
   begin
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         if not Is_Row (D, V) then
            Ray (V) := D.N_Way (J) * D.Col_Scale (V);
         end if;
      end loop;
      for I in 1 .. D.Num_Rows loop
         V := D.B_Var (I);
         if not Is_Row (D, V) then
            Ray (V) := D.B_Way (I) * D.Col_Scale (V);
         end if;
      end loop;
   end Copy_Way;

   procedure Set_Misses
     (Model : Dense_Problem; D : in out Dictionary; Ray : Vector)
   is
      V                : Variable;
      Miss, Size, Term : Number;
   begin
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         Miss := 0.0;
         Size := 0.0;
         if Is_Row (D, V) then
            for K in 1 .. D.Num_Vars loop
               Term := Clamp (Model.A (V - D.Num_Vars, K) * Ray (K));
               Miss := Clamp (Miss - Term);
               Size := Clamp (Size + abs Term);
            end loop;
            Miss := Plus_Product
              (D.N_Way (J), Miss, D.Row_Scale (V - D.Num_Vars));
            Size := Plus_Product
              (abs D.N_Way (J), Size, D.Row_Scale (V - D.Num_Vars));
         end if;
         D.Price (J) := Miss;
         D.Noise (J) := Size;
      end loop;
   end Set_Misses;

   procedure Correct_Basic_Way (D : in out Dictionary) is
      Way, Size : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         Way := D.B_Way (I);
         Size := 0.0;
         for J in 1 .. D.Num_Vars loop
            Way := Plus_Product (Way, D.T (I, J), D.Price (J));
            Size := Plus_Product (Size, abs D.T (I, J), D.Noise (J));
         end loop;
         D.B_Way (I) := (if abs Way > Row_Noise * Size then Way else 0.0);
      end loop;
   end Correct_Basic_Way;

   procedure Get_Ray
     (Model : Dense_Problem; D : in out Dictionary; Ray : in out Vector)
   is
      Passes : constant := 2;
   begin
      Copy_Way (D, Ray);
      for Pass in 1 .. Passes loop
         Set_Misses (Model, D, Ray);
         Correct_Basic_Way (D);
         Copy_Way (D, Ray);
      end loop;
      for J in Ray'Range loop
         if (Ray (J) < 0.0 and then Has_Lower (Model.Lower (J)))
           or else (Ray (J) > 0.0 and then Has_Upper (Model.Upper (J)))
         then
            Ray (J) := 0.0;
         end if;
      end loop;
   end Get_Ray;

end Optimization.Tableau;
