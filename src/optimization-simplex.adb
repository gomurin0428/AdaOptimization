pragma Ada_2022;

package body Optimization.Simplex
  with SPARK_Mode
is
   --  Prices up to this size count as zero until the end.
   Floor : constant := 1.0E-9;

   --  The weight of a row in the dual method is the square of the length of
   --  that row of the inverse of B, and no less than this.
   Least_Weight : constant := 1.0E-4;

   procedure Set_Scales (Model : Dense_Problem; S : in out State) is
      Least, Greatest, Size : Number;
      J                     : Index;
   begin
      S.F.Col_Scale := [others => 1.0];
      for Pass in 1 .. 2 loop
         for I in 1 .. S.Num_Rows loop
            Least := Limit;
            Greatest := 0.0;
            for E in 1 .. S.F.Row_Size (I) loop
               J := S.F.Row_Col (I, E);
               Size := abs Model.A (I, J) * S.F.Col_Scale (J);
               Least := Long_Float'Min (Least, Size);
               Greatest := Long_Float'Max (Greatest, Size);
            end loop;
            S.F.Row_Scale (I) := Balance (Least, Greatest);
         end loop;
         for J in 1 .. S.Num_Vars loop
            Least := Limit;
            Greatest := 0.0;
            for E in 1 .. S.F.Col_Size (J) loop
               Size := abs Model.A (S.F.Col_Row (J, E), J)
                 * S.F.Row_Scale (S.F.Col_Row (J, E));
               Least := Long_Float'Min (Least, Size);
               Greatest := Long_Float'Max (Greatest, Size);
            end loop;
            S.F.Col_Scale (J) := Balance (Least, Greatest);
         end loop;
      end loop;
      Greatest := 0.0;
      for J in 1 .. S.Num_Vars loop
         Greatest := Long_Float'Max
           (Greatest, abs Model.Cost (J) * S.F.Col_Scale (J));
      end loop;
      S.Cost_Scale := Balance (Greatest, Greatest);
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

   procedure Set_Costs (Model : Dense_Problem; S : in out State) is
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
      --  The weights belong to the variables, whose positions change.
      for I in 1 .. S.Num_Rows loop
         V := S.B_Var (I);
         if V > S.Num_Vars then
            S.Other (V - S.Num_Vars) := S.Weight (I);
         else
            S.Saved (V) := S.Weight (I);
         end if;
      end loop;
      Factorize (Model, S.F, S.Col_Place, S.Row_Place, S.B_Var);
      for I in 1 .. S.Num_Rows loop
         V := S.B_Var (I);
         S.Weight (I) :=
           (if V > S.Num_Vars then S.Other (V - S.Num_Vars)
            else S.Saved (V));
         if S.Weight (I) <= 0.0 then
            S.Weight (I) := 1.0;
         end if;
      end loop;
   end Refactor;

   --  The bounds of the scaled problem. A variable outside the basis goes to
   --  one that it has.
   procedure Set_Bounds (Model : Dense_Problem; S : in out State) is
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
              (if S.Col_Place (J) = At_Upper and then Has_High (S.Col_High (J))
               then At_Upper
               elsif Has_Low (S.Col_Low (J)) then At_Lower
               elsif Has_High (S.Col_High (J)) then At_Upper
               else At_Zero);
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
              (if S.Row_Place (I) = At_Upper and then Has_High (S.Row_High (I))
               then At_Upper
               elsif Has_Low (S.Row_Low (I)) then At_Lower
               elsif Has_High (S.Row_High (I)) then At_Upper
               else At_Zero);
         end if;
      end loop;
   end Set_Bounds;

   --  The variable V, which is one of X or a slack

   function Place_Of (S : State; V : Variable) return Place is
     (if V > S.Num_Vars then S.Row_Place (V - S.Num_Vars)
      else S.Col_Place (V));
   function Low_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then S.Row_Low (V - S.Num_Vars)
      else S.Col_Low (V));
   function High_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then S.Row_High (V - S.Num_Vars)
      else S.Col_High (V));
   function Price_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then -S.Row_Price (V - S.Num_Vars)
      else S.Col_Price (V));

   procedure Put (S : in out State; V : Variable; Where : Place) is
   begin
      if V > S.Num_Vars then
         S.Row_Place (V - S.Num_Vars) := Where;
      else
         S.Col_Place (V) := Where;
      end if;
   end Put;

   --  The value of a variable outside the basis
   function Held (Where : Place; Low, High : Number) return Number is
     (case Where is when At_Lower => Low, when At_Upper => High,
                    when others => 0.0);

   --  The values of the basic variables, and their bounds
   procedure Set_Values (Model : Dense_Problem; S : in out State) is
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
         V := S.B_Var (I);
         S.B_Low (I) := Low_Of (S, V);
         S.B_High (I) := High_Of (S, V);
      end loop;
   end Set_Values;

   procedure Set_Basic_Costs (S : in out State) is
      V : Variable;
   begin
      for I in 1 .. S.Num_Rows loop
         V := S.B_Var (I);
         S.B_Cost (I) := (if V > S.Num_Vars then 0.0 else S.Cost (V));
      end loop;
   end Set_Basic_Costs;

   --  The prices for the costs of the basic variables in B_Cost
   procedure Set_Prices
     (Model : Dense_Problem; S : in out State; Phase_One : Boolean) is
   begin
      S.Row_Price := S.B_Cost;
      Solve_Transposed (S.F, S.Row_Price);
      if Phase_One then
         S.Col_Price := [others => 0.0];
      else
         S.Col_Price := S.Cost;
      end if;
      Add_Rows (Model, S.F, -1.0, S.Row_Price, S.Col_Price);
   end Set_Prices;

   --  The same with corrections that make up for the errors of the factors;
   --  what is no more than a rounding error becomes zero.
   procedure Set_True_Prices
     (Model : Dense_Problem; S : in out State; Phase_One : Boolean)
   is
      V            : Variable;
      Factor, Term : Number;
      J            : Index;
      Largest      : Number;
   begin
      for Pass in 1 .. 3 loop
         if Phase_One then
            S.Col_Price := [others => 0.0];
            S.Saved := [others => 0.0];
            for I in 1 .. S.Num_Rows loop
               V := S.B_Var (I);
               if V <= S.Num_Vars then
                  S.Col_Price (V) := S.B_Cost (I);
                  S.Saved (V) := abs S.B_Cost (I);
               end if;
            end loop;
         else
            S.Col_Price := S.Cost;
            S.Saved := S.Cost_Size;
         end if;
         for I in 1 .. S.Num_Rows loop
            if S.Row_Price (I) /= 0.0 then
               Factor := Clamp (S.Row_Price (I) * S.F.Row_Scale (I));
               for E in 1 .. S.F.Row_Size (I) loop
                  J := S.F.Row_Col (I, E);
                  Term := Clamp
                    (Factor * (Model.A (I, J) * S.F.Col_Scale (J)));
                  S.Col_Price (J) := Clamp (S.Col_Price (J) - Term);
                  S.Saved (J) := Clamp (S.Saved (J) + abs Term);
               end loop;
            end if;
         end loop;
         exit when Pass = 3;
         Largest := 0.0;
         for I in 1 .. S.Num_Rows loop
            V := S.B_Var (I);
            if V > S.Num_Vars then
               S.Row (I) := Clamp
                 ((if Phase_One then S.B_Cost (I) else 0.0)
                  - S.Row_Price (V - S.Num_Vars));
            else
               S.Row (I) := S.Col_Price (V);
               Largest := Long_Float'Max (Largest, S.Saved (V));
            end if;
         end loop;
         Solve_Transposed (S.F, S.Row);
         for I in 1 .. S.Num_Rows loop
            S.Row_Price (I) := Clamp (S.Row_Price (I) + S.Row (I));
            if S.Row_Place (I) = Basic and then not Phase_One then
               S.Row_Price (I) := 0.0;
            elsif abs S.Row_Price (I) <= Row_Noise * Largest then
               S.Row_Price (I) := 0.0;
            end if;
         end loop;
      end loop;
      for J in 1 .. S.Num_Vars loop
         if S.Col_Place (J) = Basic
           or else abs S.Col_Price (J) <= Col_Noise * S.Saved (J)
         then
            S.Col_Price (J) := 0.0;
         end if;
      end loop;
   end Set_True_Prices;

   --  Puts each variable with two bounds where its price has the right sign.
   --  Is_Dual: then all have it.
   procedure Turn (S : in out State; Is_Dual : out Boolean) is
   begin
      Is_Dual := True;
      for J in 1 .. S.Num_Vars loop
         if S.Col_Place (J) /= Basic and then S.Col_Low (J) < S.Col_High (J)
         then
            if S.Col_Price (J) < -Floor and then S.Col_Place (J) /= At_Upper
            then
               if Has_High (S.Col_High (J)) then
                  S.Col_Place (J) := At_Upper;
               else
                  Is_Dual := False;
               end if;
            elsif S.Col_Price (J) > Floor and then S.Col_Place (J) /= At_Lower
            then
               if Has_Low (S.Col_Low (J)) then
                  S.Col_Place (J) := At_Lower;
               else
                  Is_Dual := False;
               end if;
            end if;
         end if;
      end loop;
      for I in 1 .. S.Num_Rows loop
         if S.Row_Place (I) /= Basic and then S.Row_Low (I) < S.Row_High (I)
         then
            if -S.Row_Price (I) < -Floor and then S.Row_Place (I) /= At_Upper
            then
               if Has_High (S.Row_High (I)) then
                  S.Row_Place (I) := At_Upper;
               else
                  Is_Dual := False;
               end if;
            elsif -S.Row_Price (I) > Floor
              and then S.Row_Place (I) /= At_Lower
            then
               if Has_Low (S.Row_Low (I)) then
                  S.Row_Place (I) := At_Lower;
               else
                  Is_Dual := False;
               end if;
            end if;
         end if;
      end loop;
   end Turn;

   --  Column: the sum over the columns of the basis that is that of V
   procedure Set_Column (Model : Dense_Problem; S : in out State; V : Variable)
   is
   begin
      S.Column := [others => 0.0];
      if V > S.Num_Vars then
         S.Column (V - S.Num_Vars) := 1.0;
      else
         Add_Column (Model, S.F, V, 1.0, S.Column);
      end if;
      Solve (S.F, S.Column);
   end Set_Column;

   --  V takes the place R of the basis with this value; the variable there
   --  leaves for Where.
   procedure Swap
     (S : in out State; R : Index; V : Variable; Value : Number; Where : Place)
   is
   begin
      Put (S, S.B_Var (R), Where);
      Put (S, V, Basic);
      S.B_Var (R) := V;
      S.B_Value (R) := Value;
      S.B_Low (R) := Low_Of (S, V);
      S.B_High (R) := High_Of (S, V);
      Update (S.F, R, S.Column);
   end Swap;

   ---------------------
   -- The dual method --
   ---------------------

   --  The position whose value is furthest beyond a bound, for its weight; 0
   --  if all are within them
   procedure Choose_Row
     (S      : State;
      Slack  : Slack_Size;
      R      : out Dimension;
      Is_Low : out Boolean)
   is
      Best, Miss : Number := 0.0;
      Below      : Boolean;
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
                              Slack)
         then
            Miss := Clamp
              (Long_Float'Min (1.0E40, Miss) ** 2
               / Long_Float'Max (Least_Weight, S.Weight (I)));
            if Miss > Best then
               Best := Miss;
               R := I;
               Is_Low := Below;
            end if;
         end if;
      end loop;
   end Choose_Row;

   --  A variable whose price goes to zero, at this rate for each unit that the
   --  price of the one that leaves the basis grows
   function Falls
     (Where : Place; Low, High, Rate : Number) return Boolean
   is
     (Low < High
      and then (case Where is
                   when At_Lower => Rate > Floor,
                   when At_Upper => Rate < -Floor,
                   when At_Zero | Between => abs Rate > Floor,
                   when Basic => False));

   --  How far a price is from zero
   function Left (Where : Place; Price : Number) return Number is
     (case Where is when At_Lower => Long_Float'Max (0.0, Price),
                    when At_Upper => Long_Float'Max (0.0, -Price),
                    when others => 0.0);

   function Rate_Of (S : State; V : Variable) return Number is
     (if V > S.Num_Vars then S.Row (V - S.Num_Vars) else S.Line (V));

   --  The list of variables in List_One and List_Two

   function Listed (S : State; K : Variable) return Variable is
     (if K > S.Num_Vars then S.List_Two (K - S.Num_Vars)
      else S.List_One (K));

   procedure Put_Listed (S : in out State; K, V : Variable) is
   begin
      if K > S.Num_Vars then
         S.List_Two (K - S.Num_Vars) := V;
      else
         S.List_One (K) := V;
      end if;
   end Put_Listed;

   --  The variable Q that enters the basis. Those before it in the list, 1 ..
   --  Turned, go to their other bounds: their prices change their signs
   --  before that of Q is zero, and the variable that leaves still stays
   --  beyond its bound by then.
   procedure Choose_Entering
     (S      : in out State;
      Is_Low : Boolean;
      Miss   : Number;
      Q      : out Natural;
      Turned : out Natural)
   is
      Sign    : constant Number := (if Is_Low then -1.0 else 1.0);
      Last    : Natural := 0;
      First   : Natural := 0;
      Rest    : Number := Miss;
      Longest : Number;
      Best    : Number;
      Rate    : Number;
      V, W    : Variable;
   begin
      Q := 0;
      Turned := 0;
      for V in 1 .. S.Num_Vars + S.Num_Rows loop
         if Falls (Place_Of (S, V), Low_Of (S, V), High_Of (S, V),
                   Sign * Rate_Of (S, V))
         then
            Last := Last + 1;
            Put_Listed (S, Last, V);
         end if;
      end loop;
      --  First: how many are in the groups before this one
      while First < Last loop
         Longest := Limit;
         for K in First + 1 .. Last loop
            V := Listed (S, K);
            Longest := Long_Float'Min
              (Longest,
               Clamp ((Left (Place_Of (S, V), Price_Of (S, V)) + Floor)
                      / abs Rate_Of (S, V)));
         end loop;
         Turned := First;
         Best := 0.0;
         for K in Turned + 1 .. Last loop
            V := Listed (S, K);
            Rate := abs Rate_Of (S, V);
            if Clamp (Left (Place_Of (S, V), Price_Of (S, V)) / Rate)
                 <= Longest
            then
               Rest :=
                 (if Has_Low (Low_Of (S, V)) and then Has_High (High_Of (S, V))
                  then Clamp (Rest - Rate * Clamp (High_Of (S, V)
                                                   - Low_Of (S, V)))
                  else -Limit);
               if Rate > Best then
                  Best := Rate;
                  Q := V;
               end if;
               First := First + 1;
               W := Listed (S, First);
               Put_Listed (S, First, V);
               Put_Listed (S, K, W);
            end if;
         end loop;
         exit when Rest < 0.0;
      end loop;
   end Choose_Entering;

   --  Moves the first Turned variables of the list to their other bounds.
   procedure Turn_Listed
     (Model : Dense_Problem; S : in out State; Turned : Natural)
   is
      V     : Variable;
      Width : Number;
   begin
      S.Other := [others => 0.0];
      for K in 1 .. Turned loop
         V := Listed (S, K);
         Width := Clamp (High_Of (S, V) - Low_Of (S, V));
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

   function Dot (A, B : Number_Vector) return Number is
      Sum : Number := 0.0;
   begin
      for I in A'Range loop
         if A (I) /= 0.0 then
            Sum := Plus_Product (Sum, A (I), B (I));
         end if;
      end loop;
      return Sum;
   end Dot;

   --  New factors, and everything that follows from them
   procedure Renew (Model : Dense_Problem; S : in out State) is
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
      Slack          : Slack_Size;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   is
      R             : Dimension;
      Q, Turned     : Natural;
      Idle_Limit    : constant Natural := S.Num_Vars + S.Num_Rows;
      Is_Low        : Boolean;
      Pivot, Rate   : Number;
      Fall, Step    : Number;
      Stop, Value   : Number;
      Own, Ratio    : Number;
      Idle          : Natural := 0;
      Is_Sure       : Boolean := False;
   begin
      loop
         Choose_Row (S, Slack, R, Is_Low);
         if Idle > Idle_Limit then
            Ending := Failed;
            return;
         elsif R = 0 then
            Ending := Optimal;
            return;
         elsif Count = Max_Iterations then
            Ending := Stopped;
            return;
         end if;
         S.Row := [others => 0.0];
         S.Row (R) := 1.0;
         Solve_Transposed (S.F, S.Row);
         S.Line := [others => 0.0];
         Add_Rows (Model, S.F, 1.0, S.Row, S.Line);
         Choose_Entering
           (S, Is_Low,
            (if Is_Low then Clamp (S.B_Low (R) - S.B_Value (R))
             else Clamp (S.B_Value (R) - S.B_High (R))),
            Q, Turned);
         if Q = 0 then
            --  No other variable can bring this one back to its bound.
            for I in 1 .. S.Num_Rows loop
               S.Row_Price (I) := (if Is_Low then -S.Row (I) else S.Row (I));
            end loop;
            Ending := Infeasible;
            return;
         end if;
         Set_Column (Model, S, Q);
         Rate := (if Q > S.Num_Vars then S.Row (Q - S.Num_Vars)
                  else S.Line (Q));
         Pivot := S.Column (R);
         if abs (Pivot - Rate) > 1.0E-7 * (1.0 + abs Rate)
           or else abs Pivot < Pivot_Floor
         then
            --  The factors have become too inexact.
            if S.F.Num_Updates = 0 and then Is_Sure then
               Ending := Failed;
               return;
            end if;
            Is_Sure := True;
            Renew (Model, S);
         else
            Is_Sure := False;
            Count := Count + 1;

            --  The prices
            Fall := Clamp (Price_Of (S, Q) / Rate);
            if (case Place_Of (S, Q) is
                   when At_Lower => Price_Of (S, Q) < 0.0,
                   when At_Upper => Price_Of (S, Q) > 0.0,
                   when others => True)
            then
               Fall := 0.0;
            end if;
            Idle := (if abs Fall > 1.0E-12 then 0
                     else Natural'Min (Idle, Idle_Limit) + 1);
            if Turned > 0 then
               Turn_Listed (Model, S, Turned);
            end if;
            if Fall /= 0.0 then
               for J in 1 .. S.Num_Vars loop
                  if S.Line (J) /= 0.0 then
                     S.Col_Price (J) :=
                       Plus_Product (S.Col_Price (J), -Fall, S.Line (J));
                  end if;
               end loop;
               for I in 1 .. S.Num_Rows loop
                  if S.Row (I) /= 0.0 then
                     S.Row_Price (I) :=
                       Plus_Product (S.Row_Price (I), Fall, S.Row (I));
                  end if;
               end loop;
            end if;
            if Q > S.Num_Vars then
               S.Row_Price (Q - S.Num_Vars) := 0.0;
            else
               S.Col_Price (Q) := 0.0;
            end if;

            --  The weights
            Own := Dot (S.Row, S.Row);
            S.Other := S.Row;
            Solve (S.F, S.Other);
            for I in 1 .. S.Num_Rows loop
               if S.Column (I) /= 0.0 and then I /= R then
                  Ratio := Clamp (S.Column (I) / Pivot);
                  S.Weight (I) := Long_Float'Max
                    (Clamp (S.Weight (I)
                            + Ratio * Clamp (Ratio * Own - 2.0 * S.Other (I))),
                     Least_Weight);
               end if;
            end loop;
            S.Weight (R) := Long_Float'Max
              (Least_Weight, Clamp (Own / (Pivot * Pivot)));

            --  The values
            Stop := (if Is_Low then S.B_Low (R) else S.B_High (R));
            Step := Clamp ((S.B_Value (R) - Stop) / Pivot);
            Value := Clamp
              (Held (Place_Of (S, Q), Low_Of (S, Q), High_Of (S, Q)) + Step);
            for I in 1 .. S.Num_Rows loop
               if S.Column (I) /= 0.0 then
                  S.B_Value (I) :=
                    Plus_Product (S.B_Value (I), -Step, S.Column (I));
               end if;
            end loop;
            Swap (S, R, Q, Value, (if Is_Low then At_Lower else At_Upper));
            if S.F.Num_Updates = Max_Updates then
               Renew (Model, S);
            end if;
         end if;
      end loop;
   end Run_Dual;

   -----------------------
   -- The primal method --
   -----------------------

   --  The costs of the basic variables: what they are beyond their bounds as
   --  long as one of them is
   procedure Set_Phase
     (S : in out State; Slack : Slack_Size; Phase_One : out Boolean)
   is
   begin
      Phase_One := False;
      for I in 1 .. S.Num_Rows loop
         if Has_Low (S.B_Low (I))
           and then S.B_Value (I)
                      < S.B_Low (I) - Margin (S.B_Low (I), Slack)
         then
            S.B_Cost (I) := -1.0;
            Phase_One := True;
         elsif Has_High (S.B_High (I))
           and then S.B_Value (I)
                      > S.B_High (I) + Margin (S.B_High (I), Slack)
         then
            S.B_Cost (I) := 1.0;
            Phase_One := True;
         else
            S.B_Cost (I) := 0.0;
         end if;
      end loop;
      if not Phase_One then
         Set_Basic_Costs (S);
      end if;
   end Set_Phase;

   --  The variable with the largest price (with Bland: the first one) among
   --  those that improve the objective; 0 if there is none
   procedure Choose_Column
     (S : State; Bland : Boolean; Slack : Slack_Size;
      Q : out Natural; Rises : out Boolean)
   is
      Best : Number := Slack;

      procedure Try
        (V : Variable; Price, Low, High : Number; Where : Place) is
      begin
         if abs Price > Slack and then Low < High
           and then (case Where is
                        when At_Lower => Price < 0.0,
                        when At_Upper => Price > 0.0,
                        when At_Zero | Between => True,
                        when Basic => False)
           and then (if Bland then Q = 0 else abs Price > Best)
         then
            Q := V;
            Rises := Price < 0.0;
            Best := abs Price;
         end if;
      end Try;
   begin
      Q := 0;
      Rises := True;
      for J in 1 .. S.Num_Vars loop
         Try (J, S.Col_Price (J), S.Col_Low (J), S.Col_High (J),
              S.Col_Place (J));
      end loop;
      for I in 1 .. S.Num_Rows loop
         Try (S.Num_Vars + I, -S.Row_Price (I), S.Row_Low (I), S.Row_High (I),
              S.Row_Place (I));
      end loop;
   end Choose_Column;

   --  The bound that a basic variable with this rate gets to, or No_Bound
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
            else -No_Bound));

   --  The basic variable that stops the one that moves, with the largest
   --  pivot among those that get to a bound first (within the tolerance). R =
   --  0: none does, or the one that moves gets to its other bound (Turns).
   procedure Choose_Stop
     (S : State; Bland : Boolean; Slack : Slack_Size;
      Room  : Number;
      R     : out Dimension; Turns : out Boolean;
      Stop  : out Number; Step : out Number)
   is
      Longest : Number := Limit;
      Bound   : Number;
      Ratio   : Number;
      Size    : Number := 0.0;
   begin
      R := 0;
      Stop := 0.0;
      Step := Limit;
      for I in 1 .. S.Num_Rows loop
         if abs S.B_Way (I) >= Pivot_Floor then
            Bound := Stop_Of
              (S.B_Value (I), S.B_Low (I), S.B_High (I), S.B_Way (I), Slack);
            if abs Bound < No_Bound then
               Longest := Long_Float'Min
                 (Longest,
                  Clamp ((abs (Bound - S.B_Value (I)) + Margin (Bound, Slack))
                         / abs S.B_Way (I)));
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
              (S.B_Value (I), S.B_Low (I), S.B_High (I), S.B_Way (I), Slack);
            if abs Bound < No_Bound then
               Ratio := Clamp ((Bound - S.B_Value (I)) / S.B_Way (I));
               if Ratio <= Longest
                 and then
                   (if Bland
                    then R = 0 or else S.B_Var (I) < S.B_Var (R)
                    else abs S.B_Way (I) > Size)
               then
                  R := I;
                  Stop := Bound;
                  Step := Long_Float'Max (0.0, Ratio);
                  Size := abs S.B_Way (I);
               end if;
            end if;
         end if;
      end loop;
   end Choose_Stop;

   --  From any basis, in two phases. Is_Fresh: the values come from the
   --  factors, and not from the values before the last pivot.
   procedure Run_Primal
     (Model          : Dense_Problem;
      S              : in out State;
      Slack          : Slack_Size;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Is_Fresh       : in out Boolean;
      Ending         : out Outcome)
   is
      Phase_One  : Boolean;
      Was_One    : Boolean := True;
      Rises      : Boolean;
      Turns      : Boolean;
      Q          : Natural;
      R          : Dimension;
      Stop, Step : Number;
      Value      : Number;
      Idle       : Natural := 0;
      Chances    : Natural := S.Num_Vars + S.Num_Rows;
      Returns    : Natural := 10;
   begin
      loop
         Set_Phase (S, Slack, Phase_One);
         if Phase_One and then not Was_One then
            if Returns = 0 then
               Ending := Failed;
               return;
            end if;
            Returns := Returns - 1;
         end if;
         Was_One := Phase_One;
         Set_Prices (Model, S, Phase_One);
         Choose_Column (S, Idle > Patience, Floor, Q, Rises);
         if Q = 0 and then Is_Fresh then
            Set_True_Prices (Model, S, Phase_One);
            if Chances > 0 then
               Chances := Chances - 1;
               Choose_Column (S, Idle > Patience, 0.0, Q, Rises);
            end if;
         end if;

         if Q = 0 then
            if Is_Fresh then
               Ending := (if Phase_One then Infeasible else Optimal);
               return;
            end if;
            Set_Values (Model, S);
            Is_Fresh := True;
         elsif Count = Max_Iterations then
            Ending := Stopped;
            return;
         else
            Set_Column (Model, S, Q);
            for I in 1 .. S.Num_Rows loop
               S.B_Way (I) :=
                 (if Rises then -S.Column (I) else S.Column (I));
            end loop;
            Choose_Stop
              (S, Idle > Patience, Slack,
               (if Has_Low (Low_Of (S, Q)) and then Has_High (High_Of (S, Q))
                then Clamp (High_Of (S, Q) - Low_Of (S, Q)) else Limit),
               R, Turns, Stop, Step);
            Count := Count + 1;
            Is_Fresh := False;
            if R = 0 and then not Turns then
               S.Line := [others => 0.0];
               S.Row := [others => 0.0];
               if Q > S.Num_Vars then
                  S.Row (Q - S.Num_Vars) := (if Rises then 1.0 else -1.0);
               else
                  S.Line (Q) := (if Rises then 1.0 else -1.0);
               end if;
               Ending := (if Phase_One then Failed else Unbounded);
               return;
            end if;
            Idle :=
              (if Step > 1.0E-12 then 0
               else Natural'Min (Idle, Patience) + 1);
            Value := Held (Place_Of (S, Q), Low_Of (S, Q), High_Of (S, Q));
            for I in 1 .. S.Num_Rows loop
               if S.B_Way (I) /= 0.0 then
                  S.B_Value (I) :=
                    Plus_Product (S.B_Value (I), S.B_Way (I), Step);
               end if;
            end loop;
            if Turns then
               Put (S, Q, (if Rises then At_Upper else At_Lower));
            else
               Swap
                 (S, R, Q, Clamp (Value + (if Rises then Step else -Step)),
                  (if Stop = S.B_Low (R) then At_Lower else At_Upper));
               if S.F.Num_Updates = Max_Updates then
                  Refactor (Model, S);
                  Set_Bounds (Model, S);
                  Set_Values (Model, S);
                  Is_Fresh := True;
               end if;
            end if;
         end if;
      end loop;
   end Run_Primal;

   procedure Run
     (Model          : Dense_Problem;
      S              : in out State;
      Slack          : Slack_Size;
      Use_Dual       : Boolean;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   is
      Is_Dual  : Boolean := False;
      Is_Fresh : Boolean;
      Before   : constant Natural := Count;
   begin
      Set_Bounds (Model, S);
      if Use_Dual then
         Set_Basic_Costs (S);
         Set_Prices (Model, S, Phase_One => False);
         Turn (S, Is_Dual);
      end if;
      Set_Values (Model, S);
      if Is_Dual then
         Run_Dual (Model, S, Slack, Max_Iterations, Count, Ending);
         if Ending in Infeasible | Stopped then
            return;
         end if;
      end if;
      Is_Fresh := Count = Before;
      Run_Primal (Model, S, Slack, Max_Iterations, Count, Is_Fresh, Ending);
   end Run;

   -------------
   -- Answers --
   -------------

   function Within_Bounds
     (Model : Dense_Problem; V : Index; X : Finite_Float) return Finite_Float
   is
     (Long_Float'Max (Model.Lower (V), Long_Float'Min (Model.Upper (V), X)));

   --  With corrections that make up for the errors of the factors
   procedure Get_Point
     (Model : Dense_Problem; S : in out State; X : in out Vector)
   is
      Passes  : constant := 3;
      V       : Variable;
      Sum     : Finite_Float;
      J       : Index;
      Largest : Number;
   begin
      for Pass in 1 .. Passes loop
         for J in 1 .. S.Num_Vars loop
            X (J) := (case S.Col_Place (J) is
                         when At_Lower => Model.Lower (J),
                         when At_Upper => Model.Upper (J),
                         when others => 0.0);
         end loop;
         for I in 1 .. S.Num_Rows loop
            V := S.B_Var (I);
            if V <= S.Num_Vars then
               X (V) := Within_Bounds
                 (Model, V, S.B_Value (I) * S.F.Col_Scale (V));
            end if;
         end loop;
         exit when Pass = Passes;
         Largest := 0.0;
         for I in 1 .. S.Num_Rows loop
            S.Other (I) := 0.0;
            if S.Row_Place (I) /= Basic then
               Sum := 0.0;
               for E in 1 .. S.F.Row_Size (I) loop
                  J := S.F.Row_Col (I, E);
                  Sum := Plus_Wide (Sum, Model.A (I, J), X (J));
               end loop;
               S.Other (I) := Clamp
                 (-Sum * S.F.Row_Scale (I)
                  - Held (S.Row_Place (I), S.Row_Low (I), S.Row_High (I)));
               Largest := Long_Float'Max (Largest, abs S.Other (I));
            end if;
         end loop;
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

   procedure Get_Ray
     (Model : Dense_Problem; S : in out State; Ray : in out Vector)
   is
      V    : Variable;
      J    : Index;
      Miss : Number;
   begin
      for Pass in 1 .. 3 loop
         for J in 1 .. S.Num_Vars loop
            Ray (J) := S.Line (J) * S.F.Col_Scale (J);
         end loop;
         for I in 1 .. S.Num_Rows loop
            V := S.B_Var (I);
            if V <= S.Num_Vars then
               Ray (V) := S.B_Way (I) * S.F.Col_Scale (V);
            end if;
         end loop;
         exit when Pass = 3;
         for I in 1 .. S.Num_Rows loop
            Miss := 0.0;
            if S.Row_Place (I) /= Basic then
               for E in 1 .. S.F.Row_Size (I) loop
                  J := S.F.Row_Col (I, E);
                  Miss := Clamp (Miss - Clamp (Model.A (I, J) * Ray (J)));
               end loop;
               Miss := Clamp (Miss * S.F.Row_Scale (I) - S.Row (I));
            end if;
            S.Other (I) := Miss;
         end loop;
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
