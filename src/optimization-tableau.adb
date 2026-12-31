pragma Ada_2022;

package body Optimization.Tableau
  with SPARK_Mode
is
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
         Least := 1.0E50;
         Greatest := 0.0;
         for J in 1 .. D.Num_Vars loop
            Size := abs Model.A (I, J) * D.Col_Scale (J);
            if Size > 0.0 then
               Least := Long_Float'Min (Least, Size);
               Greatest := Long_Float'Max (Greatest, Size);
            end if;
            pragma Loop_Invariant
              (Least in 0.0 .. 1.0E50 and then Greatest in 0.0 .. 1.0E50);
         end loop;
         D.Row_Scale (I) := Balance (Least, Greatest);
      end loop;
   end Scale_Rows;

   procedure Scale_Column
     (Model : Dense_Problem; D : in out Dictionary; J : Index)
   is
      Least    : Number := 1.0E50;
      Greatest : Number := 0.0;
      Size     : Number;
   begin
      for I in 1 .. D.Num_Rows loop
         Size := abs Model.A (I, J) * D.Row_Scale (I);
         if Size > 0.0 then
            Least := Long_Float'Min (Least, Size);
            Greatest := Long_Float'Max (Greatest, Size);
         end if;
         pragma Loop_Invariant
           (Least in 0.0 .. 1.0E50 and then Greatest in 0.0 .. 1.0E50);
      end loop;
      D.Col_Scale (J) := Balance (Least, Greatest);
   end Scale_Column;

   procedure Scale_Costs (Model : Dense_Problem; D : in out Dictionary) is
      Greatest : Number := 0.0;
   begin
      for J in 1 .. D.Num_Vars loop
         Greatest := Long_Float'Max
           (Greatest, abs Model.Cost (J) * D.Col_Scale (J));
         pragma Loop_Invariant (Greatest in 0.0 .. 1.0E50);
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
      D.Col_Place := [others => At_Lower];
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
         pragma Loop_Invariant (Is_Dictionary (D));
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
         elsif Where = At_Upper and then Has_High (High) then
            D.N_Value (J) := High;
         elsif Has_Low (Low) then
            Where := At_Lower;
            D.N_Value (J) := Low;
         elsif Has_High (High) then
            Where := At_Upper;
            D.N_Value (J) := High;
         else
            Where := At_Zero;
            D.N_Value (J) := 0.0;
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
            Sum := Plus_Product (Sum, D.T (I, J), D.N_Value (J));
         end loop;
         D.B_Value (I) := Sum;
      end loop;
   end Set_Values;

   procedure Set_Phase
     (D : in out Dictionary; Slack : Slack_Size; Phase_One : out Boolean)
   is
   begin
      Phase_One := False;
      for I in 1 .. D.Num_Rows loop
         if Has_Low (D.B_Low (I))
           and then D.B_Value (I)
                      < D.B_Low (I) - Margin (D.B_Low (I), Slack)
         then
            D.B_Cost (I) := -1.0;
            Phase_One := True;
         elsif Has_High (D.B_High (I))
           and then D.B_Value (I)
                      > D.B_High (I) + Margin (D.B_High (I), Slack)
         then
            D.B_Cost (I) := 1.0;
            Phase_One := True;
         else
            D.B_Cost (I) := 0.0;
         end if;
      end loop;
      if not Phase_One then
         Set_Basic_Costs (D);
      end if;
   end Set_Phase;

   procedure Set_Basic_Costs (D : in out Dictionary) is
      V : Variable;
   begin
      for I in 1 .. D.Num_Rows loop
         V := D.B_Var (I);
         D.B_Cost (I) := (if Is_Row (D, V) then 0.0 else D.Cost (V));
      end loop;
   end Set_Basic_Costs;

   procedure Set_Prices (D : in out Dictionary; Phase_One : Boolean) is
      V      : Variable;
      Factor : Number;
   begin
      for J in 1 .. D.Num_Vars loop
         V := D.N_Var (J);
         D.Price (J) :=
           (if Phase_One or else Is_Row (D, V) then 0.0 else D.Cost (V));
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

   --  Col_Price and Col_Size for the costs of the phase at hand
   procedure Set_Column_Prices
     (Model : Dense_Problem; D : in out Dictionary; Phase_One : Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D),
     Post   => Is_Dictionary (D)
   is
      V            : Variable;
      Factor, Term : Number;
   begin
      if Phase_One then
         D.Col_Price := [others => 0.0];
         D.Col_Size := [others => 0.0];
         for I in 1 .. D.Num_Rows loop
            V := D.B_Var (I);
            if not Is_Row (D, V) then
               D.Col_Price (V) := Clamp (D.B_Cost (I) / D.Col_Scale (V));
               D.Col_Size (V) := abs D.Col_Price (V);
            end if;
         end loop;
      else
         for J in 1 .. D.Num_Vars loop
            D.Col_Price (J) := Clamp (D.Cost (J) / D.Col_Scale (J));
            D.Col_Size (J) := Clamp (D.Cost_Size (J) / D.Col_Scale (J));
         end loop;
      end if;
      for I in 1 .. D.Num_Rows loop
         Factor := Clamp (D.Row_Price (I) * D.Row_Scale (I));
         if Factor /= 0.0 then
            for J in 1 .. D.Num_Vars loop
               Term := Clamp (Factor * Model.A (I, J));
               D.Col_Price (J) := Clamp (D.Col_Price (J) - Term);
               D.Col_Size (J) := Clamp (D.Col_Size (J) + abs Term);
            end loop;
         end if;
      end loop;
      for J in 1 .. D.Num_Vars loop
         D.Col_Price (J) := Clamp (D.Col_Price (J) * D.Col_Scale (J));
         D.Col_Size (J) := Clamp (D.Col_Size (J) * D.Col_Scale (J));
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
         pragma Loop_Invariant (Is_Dictionary (D));
         Set_Column_Prices (Model, D, Phase_One);
         D.Price := [others => 0.0];
         D.Noise := [others => 0.0];
         for I in 1 .. D.Num_Rows loop
            V := D.B_Var (I);
            if not Is_Row (D, V) then
               Left := D.Col_Price (V);
               Size := D.Col_Size (V);
               for J in 1 .. D.Num_Vars loop
                  D.Price (J) :=
                    Plus_Product (D.Price (J), Left, D.T (I, J));
                  D.Noise (J) :=
                    Plus_Product (D.Noise (J), Size, abs D.T (I, J));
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

   -----------
   -- Steps --
   -----------

   procedure Choose_Column
     (D     : Dictionary;
      Bland : Boolean;
      Slack : Slack_Size;
      Q     : out Dimension;
      Rises : out Boolean)
   is
      Best   : Number := Slack;
      Usable : Boolean;
   begin
      Q := 0;
      Rises := True;
      for J in 1 .. D.Num_Vars loop
         Usable := abs D.Price (J) > Slack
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

   --  Where a value that changes at Rate has to stop: at the bound ahead, or
   --  at the one that it violates if it moves towards that. Stop is No_Bound
   --  in size if there is none.
   function Stop_Of
     (Value, Low, High, Rate : Number; Slack : Slack_Size) return Number
   is
     (if Rate > 0.0
      then (if Has_Low (Low) and then Value < Low - Margin (Low, Slack)
            then Low
            elsif Has_High (High)
              and then Value <= High + Margin (High, Slack)
            then High
            else No_Bound)
      else (if Has_High (High) and then Value > High + Margin (High, Slack)
            then High
            elsif Has_Low (Low)
              and then Value >= Low - Margin (Low, Slack)
            then Low
            else -No_Bound))
   with Global => null;

   --  The largest step at which a value is beyond Bound by at most Slack
   function Late_Step
     (Value, Bound, Rate : Number; Slack : Slack_Size) return Number
   is
     (Clamp ((abs (Bound - Value) + Margin (Bound, Slack)) / abs Rate))
   with
     Global => null,
     Pre    => abs Rate >= Pivot_Floor,
     Post   => Late_Step'Result >= 0.0;

   --  The step at which it is there; negative if it is already beyond it
   function Exact_Step (Value, Bound, Rate : Number) return Number is
     (Clamp ((Bound - Value) / Rate))
   with
     Global => null,
     Pre    => abs Rate >= Pivot_Floor;

   --  Longest is the least of the late steps of the rows. Those of the columns
   --  make no difference: Choose_Stop prefers a column whose own step is not
   --  longer than this, and among such columns the one with the least step.
   procedure Get_Longest
     (D : Dictionary; Slack : Slack_Size; Longest : out Number)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Longest >= 0.0
   is
      Stop : Number;
   begin
      Longest := Limit;
      for I in 1 .. D.Num_Rows loop
         if abs D.B_Way (I) >= Pivot_Floor then
            Stop := Stop_Of
              (D.B_Value (I), D.B_Low (I), D.B_High (I), D.B_Way (I), Slack);
            if abs Stop < No_Bound then
               Longest := Long_Float'Min
                 (Longest,
                  Late_Step (D.B_Value (I), Stop, D.B_Way (I), Slack));
            end if;
         end if;
         pragma Loop_Invariant (Longest >= 0.0);
      end loop;
   end Get_Longest;

   procedure Choose_Stop
     (D     : Dictionary;
      Bland : Boolean;
      Slack : Slack_Size;
      R, K  : out Dimension;
      Stop  : out Number;
      Step  : out Number)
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
      Get_Longest (D, Slack, Longest);
      for J in 1 .. D.Num_Vars loop
         if abs D.N_Way (J) >= Pivot_Floor then
            Bound := Stop_Of
              (D.N_Value (J), D.N_Low (J), D.N_High (J), D.N_Way (J), Slack);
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
         pragma Loop_Invariant (Step >= 0.0);
      end loop;
      if K /= 0 then
         return;
      end if;
      for I in 1 .. D.Num_Rows loop
         if abs D.B_Way (I) >= Pivot_Floor then
            Bound := Stop_Of
              (D.B_Value (I), D.B_Low (I), D.B_High (I), D.B_Way (I), Slack);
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
         pragma Loop_Invariant (Step >= 0.0);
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

   procedure Run
     (Model          : Dense_Problem;
      D              : in out Dictionary;
      Slack          : Slack_Size;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   is
      Phase_One  : Boolean;
      Was_One    : Boolean := True;
      Is_Fresh   : Boolean := True;
      Rises      : Boolean;
      Q, R, K    : Dimension;
      Stop, Step : Number;
      Idle       : Natural := 0;

      --  How often the prices from A itself may still lead to another step,
      --  and how often a step of phase two may still lead back to phase one.
      --  Without a limit, two bases that the tolerances judge differently
      --  could follow each other for ever.
      Chances    : Natural := D.Num_Vars + D.Num_Rows;
      Returns    : Natural := 10;

      --  Prices up to this size wait for those from A itself to tell whether
      --  they are more than rounding errors.
      Floor      : constant := 1.0E-9;
   begin
      Set_Bounds (Model, D);
      Set_Values (D);
      loop
         pragma Loop_Invariant (Is_Dictionary (D));
         pragma Loop_Invariant (Count <= Max_Iterations);
         pragma Loop_Variant (Increases => Count, Increases => Is_Fresh);

         Set_Phase (D, Slack, Phase_One);
         if Phase_One and then not Was_One then
            if Returns = 0 then
               Ending := Failed;
               return;
            end if;
            Returns := Returns - 1;
         end if;
         if Phase_One or else Was_One or else Is_Fresh then
            Set_Prices (D, Phase_One);
         end if;
         Was_One := Phase_One;
         Choose_Column (D, Idle > Patience, Floor, Q, Rises);
         if Q = 0 and then Is_Fresh then
            Set_Row_Prices (Model, D, Phase_One);
            Set_True_Prices (Model, D, Phase_One);
            if Chances > 0 then
               Chances := Chances - 1;
               Choose_Column (D, Idle > Patience, 0.0, Q, Rises);
            end if;
         end if;

         if Q = 0 then
            --  Nothing lowers the cost; true only if the values are, too.
            if Is_Fresh then
               Ending := (if Phase_One then Infeasible else Optimal);
               return;
            end if;
            Set_Values (D);
            Is_Fresh := True;
         elsif Count = Max_Iterations then
            Ending := Stopped;
            return;
         else
            Set_Way (D, Q, Rises);
            Choose_Stop (D, Idle > Patience, Slack, R, K, Stop, Step);
            Count := Count + 1;
            Is_Fresh := False;
            if R = 0 and then K = 0 then
               Ending := (if Phase_One then Failed else Unbounded);
               return;
            end if;
            Idle :=
              (if Step > 1.0E-12 then 0
               else Natural'Min (Idle, Patience) + 1);
            Advance (D, Step);
            if R = 0 then
               Stop_Column (D, K, Stop);
            else
               Swap (D, R, Q, Stop);
            end if;
            if D.Pivots >= Refresh_Interval then
               Refactor (Model, D);
               Set_Bounds (Model, D);
               Set_Values (D);
               Is_Fresh := True;
            end if;
         end if;
      end loop;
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
     (Long_Float'Max (Model.Lower (V), Long_Float'Min (Model.Upper (V), X)))
   with
     Global => null,
     Pre    => V <= Model.Num_Vars;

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
         exit when Pass = Passes;

         for J in 1 .. D.Num_Vars loop
            V := D.N_Var (J);
            D.Price (J) := 0.0;
            if Is_Row (D, V) then
               Sum := 0.0;
               for K in 1 .. D.Num_Vars loop
                  Sum := Plus_Wide
                    (Sum, Model.A (V - D.Num_Vars, K), X (K));
               end loop;
               D.Price (J) := Clamp
                 (D.N_Value (J)
                    - Sum * D.Row_Scale (V - D.Num_Vars));
            end if;
         end loop;
         for I in 1 .. D.Num_Rows loop
            Moved := 0.0;
            for J in 1 .. D.Num_Vars loop
               Moved := Plus_Product (Moved, D.T (I, J), D.Price (J));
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
     Pre    => Is_Dictionary (D)
       and then Ray'First = 1 and then Ray'Last = D.Num_Vars;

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
         pragma Loop_Invariant (Is_Dictionary (D));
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
         pragma Loop_Invariant (Is_Dictionary (D));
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
         pragma Loop_Invariant (Is_Dictionary (D));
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
