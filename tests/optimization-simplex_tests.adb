pragma Ada_2022;

with Optimization.Basis;
with Optimization.Simplex;
with Optimization.Tableau;
with Optimization.Types;
with Sample_Problems;
with Test_Support;

package body Optimization.Simplex_Tests is
   use Optimization.Simplex;
   use Optimization.Tableau;
   use Optimization.Types;
   use Test_Support;

   --  How far a value may be beyond a bound, and the size up to which a price
   --  may have the wrong sign
   Tolerance : constant := 1.0E-9;
   Floor     : constant := 1.0E-9;

   --  How many of the problems have larger rounding errors than usual
   Num_Off : Natural := 0;

   --  Problem, state and answer. Total is N + M, the number of all variables.
   type Test_Case (N, M, Total : Index) is record
      Model : Dense_Problem (N, M);
      S     : State (N, M);
      First : Vector (1 .. N) := [others => 0.0];

      --  The weights of the dual method follow its own pivots only. With
      --  another basis, they and the signs of the prices are lost.
      Has_Weights : Boolean := True;
      Has_Signs   : Boolean := True;

      --  The largest sum of the sizes of the terms of a row so far. Values
      --  that fall from this size keep its rounding errors.
      Largest : Long_Float := 1.0;

      --  The errors that the test has put into the state, relative to the
      --  sizes of the numbers
      Error : Long_Float := 0.0;

      --  Rounding errors may be larger than usual in a few random problems,
      --  and have been so in this one.
      Is_Random : Boolean := True;
      Is_Off    : Boolean := False;

      --  The factors are not those of the basis (Make_Dependent).
      Is_Dependent : Boolean := False;

      --  The state before the pivot: what the method knows, how many updates
      --  the factors have, whether there are no such errors, the objective
      --  that the method makes better and the costs of this, which variables
      --  are in the basis, their values, and the weights of the primal method
      Before   : Simplex.Progress;
      Updates  : Natural := 0;
      Is_Clean : Boolean := True;
      Value    : Long_Float := 0.0;
      Shift    : Number_Vector (1 .. N) := [others => 0.0];
      Is_Basic : Flag_Vector (1 .. Total) := [others => False];
      X        : Number_Vector (1 .. Total) := [others => 0.0];
      Weight   : Number_Vector (1 .. Total) := [others => 1.0];
   end record;

   --  A sum, and the sizes of its terms
   type Sum_Of_Terms is record
      Sum, Size : Long_Float := 0.0;
   end record;

   procedure Add (T : in out Sum_Of_Terms; A, B : Long_Float) is
   begin
      T.Sum := T.Sum + A * B;
      T.Size := T.Size + abs (A * B);
   end Add;

   --  Whether the sum is zero but for errors of this size
   function Is_Zero (T : Sum_Of_Terms; Error : Long_Float) return Boolean is
     (abs T.Sum <= Error * (1.0 + T.Size));

   -----------------
   -- The problem --
   -----------------

   --  1 .. N are the variables X; the rest are the slacks in the scaled
   --  equations A * X + S = 0.

   function Entry_At (C : Test_Case; I : Index; V : Variable)
      return Long_Float
   is
     (if V <= C.N
      then C.Model.A (I, V) * C.S.F.Col_Scale (V) * C.S.F.Row_Scale (I)
      elsif V = C.N + I then 1.0
      else 0.0);

   function Low_Of (C : Test_Case; V : Variable) return Number is
     (if V <= C.N
      then (if Has_Lower (C.Model.Lower (V))
            then C.Model.Lower (V) / C.S.F.Col_Scale (V) else -No_Bound)
      elsif Has_Upper (C.Model.Row_Max (V - C.N))
      then -C.Model.Row_Max (V - C.N) * C.S.F.Row_Scale (V - C.N)
      else -No_Bound);

   function High_Of (C : Test_Case; V : Variable) return Number is
     (if V <= C.N
      then (if Has_Upper (C.Model.Upper (V))
            then C.Model.Upper (V) / C.S.F.Col_Scale (V) else No_Bound)
      elsif Has_Lower (C.Model.Row_Min (V - C.N))
      then -C.Model.Row_Min (V - C.N) * C.S.F.Row_Scale (V - C.N)
      else No_Bound);

   function Place_Of (C : Test_Case; V : Variable) return Place is
     (if V <= C.N then C.S.Col_Place (V) else C.S.Row_Place (V - C.N));

   function Price_Of (C : Test_Case; V : Variable) return Number is
     (if V <= C.N then C.S.Col_Price (V) else -C.S.Row_Price (V - C.N));

   --  The values of all variables
   function Values_Of (C : Test_Case) return Number_Vector is
      X : Number_Vector (1 .. C.Total);
   begin
      for V in X'Range loop
         X (V) := (case Place_Of (C, V) is
                      when At_Lower => Low_Of (C, V),
                      when At_Upper => High_Of (C, V),
                      when others   => 0.0);
      end loop;
      for I in 1 .. C.M loop
         X (C.S.B_Var (I)) := C.S.B_Value (I);
      end loop;
      return X;
   end Values_Of;

   --  The numbers are right, but for rounding errors. In a few of the random
   --  problems, the sizes of the numbers or small pivots make these larger
   --  than usual.
   procedure Check_Near
     (C : in out Test_Case; Is_Right : Boolean; Name : String)
   is
      Most : constant := 3;
   begin
      if not C.Is_Random then
         Check (Is_Right, Name);
      elsif not (Is_Right or else C.Is_Off) then
         C.Is_Off := True;
         Num_Off := Num_Off + 1;
         Check (Num_Off <= Most, Name & " (others before)");
      end if;
   end Check_Near;

   ---------------
   -- The state --
   ---------------

   procedure Check_Basis (C : Test_Case; Name : String) is
      S     : State renames C.S;
      Count : Natural := 0;
   begin
      for V in 1 .. C.Total loop
         if Place_Of (C, V) = Basic then
            Count := Count + 1;
         end if;
      end loop;
      Check (Count = C.M
             and then
               (for all I in 1 .. C.M =>
                  Place_Of (C, S.B_Var (I)) = Basic
                  and then (for all K in 1 .. I - 1 =>
                              S.B_Var (K) /= S.B_Var (I))),
             Name & ": a basis that is none");
      Check ((for all I in 1 .. C.M =>
                S.B_Low (I) = Low_Of (C, S.B_Var (I))
                and then S.B_High (I) = High_Of (C, S.B_Var (I))),
             Name & ": other bounds");
      Check ((for all V in 1 .. C.Total =>
                (case Place_Of (C, V) is
                    when At_Lower => Has_Low (Low_Of (C, V)),
                    when At_Upper => Has_High (High_Of (C, V)),
                    when others   => True)),
             Name & ": a variable at a bound that it does not have");
   end Check_Basis;

   procedure Check_Values (C : in out Test_Case; Name : String) is
      X : constant Number_Vector := Values_Of (C);
      T : Sum_Of_Terms;
   begin
      for I in 1 .. C.M loop
         T := (others => <>);
         for V in X'Range loop
            Add (T, Entry_At (C, I, V), X (V));
         end loop;
         C.Largest := Long_Float'Max (C.Largest, T.Size);
         Check_Near (C, abs T.Sum <= (1.0E-10 + C.Error) * C.Largest,
                     Name & ": wrong values");
      end loop;
   end Check_Values;

   function In_Dual_Method (C : Test_Case) return Boolean is
     (C.S.Now.Stage = In_Dual);

   function In_Phase_One (C : Test_Case) return Boolean is
     (C.S.Now.Stage = In_Primal and then C.S.Now.Was_One);

   --  Whether the prices are as the method needs them: a variable that comes
   --  into the basis of the dual method with the wrong sign keeps its price.
   function Has_Prices (C : Test_Case) return Boolean is
     (C.Has_Signs or else not In_Dual_Method (C));

   --  The costs of the phase at hand, which only the primal method keeps, and
   --  the prices that belong to them
   procedure Check_Prices (C : in out Test_Case; Name : String) is
      S    : State renames C.S;
      Cost : Number_Vector (1 .. C.Total) := [others => 0.0];
      T    : Sum_Of_Terms;
   begin
      for V in 1 .. C.N loop
         Cost (V) := (if In_Phase_One (C) then S.Shift (V)
                      else S.Cost (V) + S.Shift (V));
      end loop;
      for I in 1 .. C.M loop
         if In_Phase_One (C) then
            Cost (S.B_Var (I)) := Cost (S.B_Var (I))
              + Way_Out (S.B_Value (I), S.B_Low (I), S.B_High (I), Tolerance);
         end if;
         Check (In_Dual_Method (C) or else S.B_Cost (I) = Cost (S.B_Var (I)),
                Name & ": other costs");
      end loop;
      for V in Cost'Range loop
         T := (others => <>);
         Add (T, 1.0, Cost (V));
         for I in 1 .. C.M loop
            Add (T, -S.Row_Price (I), Entry_At (C, I, V));
         end loop;
         if Place_Of (C, V) /= Basic then
            Add (T, -1.0, Price_Of (C, V));
         end if;
         Check_Near (C, Is_Zero (T, 1.0E-9 + C.Error),
                     Name & ": wrong prices");
      end loop;
   end Check_Prices;

   --  The sign that the price of a variable must not have
   function Can_Improve (C : Test_Case; V : Variable; Least : Long_Float)
      return Boolean
   is
     (Low_Of (C, V) < High_Of (C, V)
      and then (case Place_Of (C, V) is
                   when At_Lower          => Price_Of (C, V) < -Least,
                   when At_Upper          => Price_Of (C, V) > Least,
                   when At_Zero | Between => abs Price_Of (C, V) > Least,
                   when Basic             => False));

   --  Each weight of the dual method is the square of the length of a row of
   --  the inverse of the basis, and not too small to divide by.
   procedure Check_Weights (C : in out Test_Case; Name : String) is
      Least : constant := 1.0E-4;
      Y     : Number_Vector (1 .. C.M);
      T     : Sum_Of_Terms;
   begin
      for I in 1 .. C.M loop
         Y := [others => 0.0];
         Y (I) := 1.0;
         Basis.Solve_Transposed (C.S.F, Y);
         T := (others => <>);
         for Part of Y loop
            Add (T, Part, Part);
         end loop;
         Check_Near (C, abs (C.S.Weight (I) - Long_Float'Max (Least, T.Sum))
                          <= 1.0E-6 * T.Sum + Least,
                     Name & ": a wrong weight");
      end loop;
   end Check_Weights;

   --  The next variable of the primal method is the one that improves the
   --  objective most for its weight, or the first one for Bland's rule. Only
   --  if there is none with a price beyond Floor, one with a smaller price
   --  may come.
   procedure Check_Choice (C : Test_Case; Name : String) is
      S : State renames C.S;
      Q : constant Natural := S.Now.Q;

      function Worth (V : Variable) return Long_Float is
        (Price_Of (C, V) ** 2
           / (if V <= C.N then S.Col_Weight (V)
              else S.Row_Weight (V - C.N)));
   begin
      Check (Q in 1 .. C.Total
             and then Can_Improve (C, Q, 0.0)
             and then S.Now.Rises = (Price_Of (C, Q) < 0.0),
             Name & ": a variable that does not improve anything");
      Check ((for all W of S.Col_Weight => W in 1.0 .. 1.0E7)
             and then (for all W of S.Row_Weight => W in 1.0 .. 1.0E7),
             Name & ": a weight out of range");
      if S.Now.Idle > Patience then
         Check ((for all V in 1 .. Q - 1 => not Can_Improve (C, V, Floor)),
                Name & ": not the first variable");
      else
         Check ((for all V in 1 .. C.Total =>
                   not Can_Improve (C, V, Floor)
                   or else Worth (V) <= (1.0 + 1.0E-9) * Worth (Q)),
                Name & ": not the best variable");
      end if;
   end Check_Choice;

   --  How far the values are beyond their bounds in phase one; otherwise the
   --  objective. Both with the shifts
   function Value_Of (C : Test_Case) return Sum_Of_Terms is
      X : constant Number_Vector := Values_Of (C);
      T : Sum_Of_Terms;
   begin
      for V in X'Range loop
         if V <= C.N then
            Add (T, C.S.Shift (V), X (V));
         end if;
         if In_Phase_One (C) then
            Add (T, 1.0, Excess (X (V), Low_Of (C, V), High_Of (C, V)));
         elsif V <= C.N then
            Add (T, C.S.Cost (V), X (V));
         end if;
      end loop;
      return T;
   end Value_Of;

   --  First is a feasible point, but for the errors of its values.
   procedure Check_First (C : in out Test_Case; Name : String) is
      T    : Sum_Of_Terms;
      Miss : Long_Float;
   begin
      for I in 1 .. C.M loop
         T := (others => <>);
         for J in 1 .. C.N loop
            Add (T, Entry_At (C, I, J), C.First (J) / C.S.F.Col_Scale (J));
         end loop;
         Miss := Excess (-T.Sum, C.S.Row_Low (I), C.S.Row_High (I));
         Check_Near
           (C, abs Miss <= 1.0E-6 * (1.0 + T.Size) + 1.0E-10 * C.Largest,
            Name & ": a first point that is not feasible");
      end loop;
   end Check_First;

   --  A state in which a pivot comes next
   procedure Check_State (C : in out Test_Case; Name : String) is
      S : State renames C.S;
   begin
      Check_Basis (C, Name);
      Check_Values (C, Name);
      if Has_Prices (C) then
         Check_Prices (C, Name);
      end if;
      if In_Dual_Method (C) then
         Check (not C.Has_Signs
                or else (for all V in 1 .. C.Total =>
                           not Can_Improve (C, V, 1.0E-7)),
                Name & ": a price with the wrong sign");
         Check ((for all Shift of S.Shift => Shift = 0.0),
                Name & ": shifts from before");
         Check (not S.Now.Is_Sure, Name & ": one chance only");
         if C.Has_Weights then
            Check_Weights (C, Name);
         end if;
      else
         C.Has_Weights := False;
         Check_Choice (C, Name);
         Check ((for all V in 1 .. C.N =>
                   S.Cost (V)
                     = (if C.Model.Sense = Minimize then 1.0 else -1.0)
                       * (C.Model.Cost (V) * S.F.Col_Scale (V)
                            * S.Cost_Scale)),
                Name & ": the costs of another problem");
         if not In_Phase_One (C) then
            Check_First (C, Name);
         end if;
      end if;
   end Check_State;

   ---------------
   -- The pivot --
   ---------------

   --  Keeps the state for a look at the next pivot.
   procedure Keep (C : in out Test_Case) is
   begin
      C.Before := C.S.Now;
      C.Updates := C.S.F.Num_Updates;
      C.Is_Clean := C.Error = 0.0;
      C.Value := Value_Of (C).Sum;
      C.Shift := C.S.Shift;
      C.X := Values_Of (C);
      for V in 1 .. C.Total loop
         C.Is_Basic (V) := Place_Of (C, V) = Basic;
         C.Weight (V) := (if V <= C.N then C.S.Col_Weight (V)
                          else C.S.Row_Weight (V - C.N));
      end loop;
   end Keep;

   --  The dual method raises the objective up to that of the best point; the
   --  primal one lowers it, or the distance from a feasible point.
   procedure Check_Progress (C : in out Test_Case; Name : String) is
      T     : constant Sum_Of_Terms := Value_Of (C);
      Error : constant Long_Float :=
        1.0E-7 * (1.0 + T.Size) + 1.0E-10 * C.Largest;
   begin
      if Has_Prices (C)
        and then C.Before.Was_One = C.S.Now.Was_One
        and then C.Shift = C.S.Shift
      then
         Check_Near (C, (if In_Dual_Method (C) then T.Sum >= C.Value - Error
                         else T.Sum <= C.Value + Error),
                     Name & ": a step back");
      end if;
   end Check_Progress;

   --  A pivot that changes nothing but the basis counts as idle. A value may
   --  get to its bound from nearby, though. Only if all values are small, a
   --  step that counts can be seen for sure.
   procedure Check_Idle (C : in out Test_Case; Name : String) is
      X     : constant Number_Vector := Values_Of (C);
      Most  : constant Natural :=
        (if In_Dual_Method (C) then C.Total else Patience);
      Moved : Long_Float := 0.0;
   begin
      for V in X'Range loop
         Moved := Long_Float'Max
           (Moved,
            (if not In_Dual_Method (C)
             then abs (X (V) - C.X (V)) / (C.Largest + abs X (V))
             elsif C.Is_Basic (V) and then Place_Of (C, V) /= Basic
             then abs Price_Of (C, V)
             else 0.0));
      end loop;
      if Moved > 1.0E-8 then
         Check_Near (C, C.S.Now.Idle = 0,
                     Name & ": a step that does not count");
      elsif Moved = 0.0 and then (for all Value of X => abs Value < 1000.0)
      then
         Check (C.S.Now.Idle = Integer'Min (C.Before.Idle, Most) + 1,
                Name & ": no step, but it counts");
      end if;
   end Check_Idle;

   --  The weight of a variable is at least what its way along that of the one
   --  that came into the basis adds to it. Once one is large, all begin again.
   procedure Check_Devex (C : in out Test_Case; Name : String) is
      S       : State renames C.S;
      Q       : constant Variable := C.Before.Q;
      Y       : Number_Vector (1 .. C.M) := [others => 0.0];
      Weight  : Number_Vector (1 .. C.Total) := C.Weight;
      Largest : Long_Float := 1.0;
      T       : Sum_Of_Terms;
   begin
      for I in Y'Range loop
         if S.B_Var (I) = Q then
            Y (I) := 1.0;
         end if;
      end loop;
      if Place_Of (C, Q) = Basic then
         Basis.Solve_Transposed (S.F, Y);
         for V in Weight'Range loop
            if Place_Of (C, V) /= Basic then
               T := (others => <>);
               for I in Y'Range loop
                  Add (T, Y (I), Entry_At (C, I, V));
               end loop;
               Weight (V) := Long_Float'Max
                 ((if C.Is_Basic (V) then 1.0 else Weight (V)),
                  T.Sum ** 2 * C.Weight (Q));
               Largest := Long_Float'Max (Largest, Weight (V));
            end if;
         end loop;
      end if;
      if Largest > 1.0E7 then
         Weight := [others => 1.0];
      end if;
      Check_Near
        (C, (for all V in Weight'Range =>
               Place_Of (C, V) = Basic
               or else
               abs ((if V <= C.N then S.Col_Weight (V)
                     else S.Row_Weight (V - C.N)) - Weight (V))
                 <= 1.0E-6 * Weight (V)),
         Name & ": a wrong weight of the primal method");
   end Check_Devex;

   --  With Bland's rule, the variable that leaves the basis is the first one
   --  of those that are at a bound on the way at the same time.
   procedure Check_First_Stop (C : in out Test_Case; Name : String) is
      S    : State renames C.S;
      Left : Natural := 0;
      V    : Variable;
   begin
      for W in 1 .. C.Total loop
         if C.Is_Basic (W) and then Place_Of (C, W) /= Basic then
            Left := W;
         end if;
      end loop;
      if Left > 0 and then S.F.Num_Updates > 0 and then not S.Now.Is_Fresh
      then
         for I in 1 .. C.M loop
            V := S.B_Var (I);
            Check_Near
              (C, V >= Left
                  or else V = C.Before.Q
                  or else C.X (V) not in S.B_Low (I) .. S.B_High (I)
                  or else
                    (if S.B_Way (I) > Pivot_Floor
                     then S.B_High (I) - S.B_Value (I) > 1.0E-12
                     elsif S.B_Way (I) < -Pivot_Floor
                     then S.B_Value (I) - S.B_Low (I) > 1.0E-12),
               Name & ": not the first variable that stops");
         end loop;
      end if;
   end Check_First_Stop;

   --  Shifts are for the costs of one phase, and only come when nothing else
   --  improves the objective.
   procedure Check_Shifts (C : Test_Case; Name : String) is
      Same_Phase : constant Boolean :=
        C.Before.Was_One = C.S.Now.Was_One
        and then C.Before.Returns = C.S.Now.Returns;
   begin
      if C.Before.Chances = C.S.Now.Chances then
         Check (C.S.Shift = [for V in 1 .. C.N =>
                               (if Same_Phase then C.Shift (V) else 0.0)],
                Name & ": other shifts");
      end if;
   end Check_Shifts;

   procedure Check_Pivot (C : in out Test_Case; Name : String) is
   begin
      if C.Before.Stage = C.S.Now.Stage then
         if C.Is_Clean then
            Check_Progress (C, Name);
            Check_Idle (C, Name);
         end if;
         if In_Dual_Method (C) then
            Check (C.S.F.Num_Updates = 0
                   or else
                     (for all V in 1 .. C.Total =>
                        C.Is_Basic (V)
                        or else Place_Of (C, V) /= Basic
                        or else Price_Of (C, V) = 0.0),
                   Name & ": a price of the variable that came in");
         else
            Check_Devex (C, Name);
            Check_Shifts (C, Name);
            if C.Before.Idle > Patience then
               Check_First_Stop (C, Name);
            end if;
         end if;
      elsif C.Is_Clean and then not In_Dual_Method (C) then
         Check ((for all Weight of C.S.Col_Weight => Weight = 1.0)
                and then (for all Weight of C.S.Row_Weight => Weight = 1.0),
                Name & ": weights from before");
      end if;
   end Check_Pivot;

   ----------------
   -- The answer --
   ----------------

   --  Errors in the values, which Get_Point has to make up for: in rows whose
   --  slacks are outside the basis, as the factors leave them. Values beyond
   --  a bound are not part of the point.
   procedure Check_Point (C : in out Test_Case; Name : String) is
      Value   : constant Number_Vector := C.S.B_Value;
      Change  : Number_Vector (1 .. C.M);
      Is_Near : Boolean;
      X       : Vector (1 .. C.N) := [others => 0.0];
      T       : Sum_Of_Terms;
      Miss    : Long_Float := 0.0;
      Largest : Long_Float := 1.0;
   begin
      for I in Change'Range loop
         Change (I) := (if C.S.Row_Place (I) = Basic then 0.0
                        else 1.0E-6 * (Real - 0.5));
      end loop;
      Basis.Solve (C.S.F, Change);
      for I in Change'Range loop
         C.S.B_Value (I) := Clamp (C.S.B_Value (I) + Change (I));
      end loop;
      Is_Near := (for some I in Value'Range =>
                    C.S.B_Value (I) not in C.S.B_Low (I) .. C.S.B_High (I));
      C.S.Other := [others => 1.0];
      Get_Point (C.Model, C.S, X);
      for I in 1 .. C.M loop
         T := (others => <>);
         for J in 1 .. C.N loop
            Add (T, C.Model.A (I, J), X (J));
         end loop;
         if C.S.Row_Place (I) in At_Lower | At_Upper then
            Add (T, -1.0, (if C.S.Row_Place (I) = At_Lower
                           then C.Model.Row_Max (I)
                           else C.Model.Row_Min (I)));
            Miss := Long_Float'Max (Miss, abs T.Sum);
         end if;
         Largest := Long_Float'Max (Largest, T.Size);
      end loop;
      Check_Near (C, Miss <= 1.0E-11 * Largest,
                  Name & ": a point beside a row");
      Check_Near
        (C, Is_Near
            or else
              (for all I in Value'Range =>
                 abs (C.S.B_Value (I) - Value (I)) <= 1.0E-10 * C.Largest),
         Name & ": other values for the point");
   end Check_Point;

   --  The same for the direction
   procedure Check_Ray (C : in out Test_Case; Name : String) is
      Ray : Vector (1 .. C.N) := [others => 0.0];
      T   : Sum_Of_Terms;
   begin
      for Way of C.S.B_Way loop
         Way := Way * (1.0 + 1.0E-6 * (Real - 0.5)) + 1.0E-14 * (Real - 0.5);
      end loop;
      Get_Ray (C.Model, C.S, Ray);
      for I in 1 .. C.M loop
         if C.S.Row_Place (I) /= Basic then
            T := (others => <>);
            for J in 1 .. C.N loop
               Add (T, Entry_At (C, I, J), Ray (J) / C.S.F.Col_Scale (J));
            end loop;
            Add (T, 1.0, C.S.Row (I));
            Check_Near (C, Is_Zero (T, 1.0E-12),
                        Name & ": a direction off a row");
         end if;
      end loop;
      Check ((for all J in Ray'Range =>
                (if Has_Lower (C.Model.Lower (J)) then Ray (J) >= 0.0)
                and then
                  (if Has_Upper (C.Model.Upper (J)) then Ray (J) <= 0.0)),
             Name & ": a direction beyond a bound");
   end Check_Ray;

   --  New factors change the order of the basis, and nothing else. A slack
   --  that has to take the place of another variable begins with the weight 1.
   procedure Check_Refactor (C : in out Test_Case; Name : String) is
      Weight : Number_Vector (1 .. C.Total) := [others => 1.0];
   begin
      for I in 1 .. C.M loop
         Weight (C.S.B_Var (I)) := C.S.Weight (I);
      end loop;
      Refactor (C.Model, C.S);
      Check ((for all I in 1 .. C.M =>
                C.S.Weight (I) = Weight (C.S.B_Var (I))),
             Name & ": the weight of another variable");
   end Check_Refactor;

   procedure Check_End
     (C : in out Test_Case; Ending : Outcome; Name : String) is
   begin
      case Ending is
         when Optimal =>
            Check ((for all I in 1 .. C.M =>
                      Way_Out (C.S.B_Value (I), Low_Of (C, C.S.B_Var (I)),
                               High_Of (C, C.S.B_Var (I)), Tolerance) = 0.0),
                   Name & ": an optimum beyond a bound");
            Check ((for all V in 1 .. C.Total =>
                      not Can_Improve (C, V, 1.0E-8)),
                   Name & ": an optimum that is none");
            Check ((for all Shift of C.S.Shift => abs Shift <= 1.0E-6),
                   Name & ": the optimum of another problem");
            C.Error := 0.0;
            Check_Values (C, Name);
            Check_Point (C, Name);

         when Unbounded =>
            Check_Ray (C, Name);

         when others =>
            null;
      end case;
      Check_Refactor (C, Name);
   end Check_End;

   --  Updates the factors with the variable at position R of the basis, as if
   --  it came there from outside.
   procedure Update_Place (C : in out Test_Case; R : Index) is
      Column, Row : Number_Vector (1 .. C.M);
   begin
      for I in Column'Range loop
         Column (I) := Entry_At (C, I, C.S.B_Var (R));
      end loop;
      Basis.Solve_Entering (C.S.F, Column);
      Basis.Solve_Row (C.S.F, R, Row);
      Basis.Update (C.S.F, R, Column (R));
   end Update_Place;

   --  Leaves room for one more update. The next pivot leads to new factors,
   --  which it takes a large problem to get to otherwise.
   procedure Fill_Updates (C : in out Test_Case) is
   begin
      while C.S.F.Num_Updates < Basis.Max_Updates - 1 loop
         Update_Place (C, Int (1, C.M));
      end loop;
   end Fill_Updates;

   ----------------------
   -- Unusual problems --
   ----------------------

   --  Errors as they come with many updates, only larger. New factors have to
   --  make up for them. Values stay on their sides of their bounds.
   procedure Damage (C : in out Test_Case) is
      procedure Change (Numbers : in out Number_Vector) is
      begin
         for Value of Numbers loop
            Value := Value * (1.0 + 1.0E-7 * (Real - 0.5));
         end loop;
      end Change;

      Value : constant Number_Vector := C.S.B_Value;
   begin
      Change (C.S.B_Value);
      for I in Value'Range loop
         if Way_Out (C.S.B_Value (I), C.S.B_Low (I), C.S.B_High (I), 0.0)
           /= Way_Out (Value (I), C.S.B_Low (I), C.S.B_High (I), 0.0)
         then
            C.S.B_Value (I) := Value (I);
         end if;
      end loop;
      Change (C.S.Row_Price);
      Change (C.S.Col_Price);
      C.Error := 1.0E-6;
   end Damage;

   --  Puts a variable into the basis whose column depends on those of the
   --  others there. New factors leave one of them out, which then has to find
   --  a bound that it has.
   procedure Make_Dependent (C : in out Test_Case) is
      procedure Put (V : Variable; Where : Place) is
      begin
         if V <= C.N then
            C.S.Col_Place (V) := Where;
         else
            C.S.Row_Place (V - C.N) := Where;
         end if;
      end Put;

      Column : Number_Vector (1 .. C.M);
      V, Old : Variable;
      R      : Index;
   begin
      for Attempt in 1 .. 20 loop
         V := Int (1, C.Total);
         R := Int (1, C.M);
         if Place_Of (C, V) /= Basic and then V /= C.S.Now.Q then
            for I in Column'Range loop
               Column (I) := Entry_At (C, I, V);
            end loop;
            Basis.Solve (C.S.F, Column);
            if abs Column (R) < 1.0E-12 then
               Old := C.S.B_Var (R);
               Put (Old, (if Has_Low (Low_Of (C, Old)) then At_Lower
                          elsif Has_High (High_Of (C, Old)) then At_Upper
                          else At_Zero));
               Put (V, Basic);
               C.S.B_Var (R) := V;
               C.Is_Dependent := True;
               C.Has_Weights := False;
               C.Has_Signs := False;
               return;
            end if;
         end if;
      end loop;
   end Make_Dependent;

   --  Weights of the primal method as they are after many pivots, for the
   --  next choice
   procedure Set_Weights (C : in out Test_Case) is
   begin
      C.S.Now.Q := 0;
      for Weight of C.S.Col_Weight loop
         Weight := 10.0 ** Int (0, 6);
      end loop;
      for Weight of C.S.Row_Weight loop
         Weight := 10.0 ** Int (0, 6);
      end loop;
   end Set_Weights;

   --  Large shifts in phase one, which must not get into the costs of the
   --  problem
   procedure Set_Shifts (C : in out Test_Case) is
   begin
      for Shift of C.S.Shift loop
         Shift := 0.01 * Long_Float (Int (-3, 3));
      end loop;
      C.S.Now.Is_Priced := False;
      C.S.Now.Q := 0;
   end Set_Shifts;

   type Rule is (Any_Rule, Bland);

   --  One pivot after the other, if the problem is valid. With Bland's rule,
   --  every pivot comes as if the ones before had led nowhere for long.
   procedure Solve
     (C : in out Test_Case; Use_Dual : Boolean; By : Rule; Name : String)
   is
      Count  : Natural := 0;
      Ending : Outcome;

      procedure Go_On (Max_Iterations : Natural) is
      begin
         Run (C.Model, C.S, Tolerance, Gap => 1.0E-7, Use_Dual => Use_Dual,
              Max_Iterations => Max_Iterations, First => C.First,
              Count => Count, Ending => Ending);
      end Go_On;

      --  Sometimes, the next pivot is another one than it would have been.
      procedure Change_Course (Pivots : Natural; Place : String) is
      begin
         if In_Dual_Method (C) then
            if Chance (5) then
               --  It gives up after one more.
               C.S.Now.Idle := C.Total;
               Go_On (Pivots);
               Check (In_Dual_Method (C), Place & ": gives up too early");
               C.S.Now.Idle := C.Total + 1;
               Go_On (Pivots);
               Check (Ending /= Stopped or else not In_Dual_Method (C),
                      Place & ": never gives up");
            end if;
         elsif By = Bland then
            if Can_Improve (C, C.S.Now.Q, 2.0 * Floor) then
               C.S.Now.Q := 0;
               C.S.Now.Idle := Patience + (if Chance (90) then 1 else 0);
               Go_On (Pivots);
               Check (Ending = Stopped, Place & ": an end");
            end if;
         elsif Chance (10) then
            Set_Weights (C);
            Go_On (Pivots);
         elsif In_Phase_One (C) and then Chance (10) then
            Set_Shifts (C);
            Go_On (Pivots);
         end if;
      end Change_Course;

   begin
      if not Is_Valid (C.Model) then
         return;
      end if;
      C.Before := (others => <>);
      C.Updates := 0;
      C.Largest := 1.0;
      C.Error := 0.0;
      C.Has_Signs := True;
      C.Is_Dependent := False;
      for Pivots in 0 .. 10 * C.Total loop
         Go_On (Pivots);
         exit when Ending /= Stopped;
         declare
            Place  : constant String := Name & "," & Pivots'Image & " pivots";
            Is_New : constant Boolean := C.S.F.Num_Updates < C.Updates;
         begin
            Check (Count = Pivots, Place & ": another count");
            Check (Pivots > 0 or else C.S.Now.Idle = 0,
                   Place & ": idle pivots from before");
            if Is_New then
               C.Error := 0.0;
            end if;
            if Is_New or else not C.Is_Dependent then
               Check_State (C, Place);
               if not C.Is_Dependent then
                  Check_Pivot (C, Place);
               end if;
               C.Is_Dependent := False;
               Change_Course (Pivots, Place);
               exit when Ending /= Stopped;
               Check_State (C, Place);
               if Chance (10) then
                  Fill_Updates (C);
                  Damage (C);
                  if Chance (30) then
                     Make_Dependent (C);
                     declare
                        Copy : Test_Case := C;
                     begin
                        Check_Refactor (Copy, Place);
                     end;
                  end if;
               end if;
            end if;
         end;
         Keep (C);
      end loop;
      Check (Ending /= Stopped, Name & ": no end");
      if C.Is_Dependent then
         Refactor (C.Model, C.S);
         C.Has_Weights := False;
      else
         Check_End (C, Ending, Name);
      end if;
   end Solve;

   --  A random problem, and then others with the same matrix, each from the
   --  basis of the one before
   procedure Try (Number : Positive) is
      use Sample_Problems;
      N, M : Index;
      By   : Rule;
   begin
      Seed (Number);
      N := Int (1, Most (8, Number));
      M := Int (1, Most (8, Number));
      By := (if Chance (10) then Bland else Any_Rule);
      declare
         Name   : constant String := "pivots" & Number'Image;
         C      : Test_Case (N, M, Total => N + M);
         Answer : Solution (N, M);
      begin
         case Int (1, 5) is
            when 1      => Set_Random (C.Model);
            when 2      => Set_Planted (C.Model, Answer);
            when 3      => Set_Hard (C.Model, Answer);
            when 4      => Set_Infeasible (C.Model, Answer);
            when others => Set_Unbounded (C.Model, Answer);
         end case;
         if Chance (20) then
            Set_Far_Bounds (C.Model);
         end if;
         Start (C.Model, C.S);
         Solve (C, Use_Dual => Chance (70), By => By, Name => Name);
         for Round in 1 .. 2 loop
            Change (C.Model);
            Solve (C, Use_Dual => True, By => By, Name => Name & ", again");
         end loop;
      end;
   end Try;

   --  Bland's rule leads out of each circle, if all variables follow it.
   procedure Test_Circles is
      C    : Test_Case (N => 5, M => 4, Total => 9);
      Best : Long_Float;
   begin
      C.Is_Random := False;
      for Number in Sample_Problems.Circle loop
         Sample_Problems.Set_Circle (C.Model, Number, Best);
         Start (C.Model, C.S);
         Solve (C, Use_Dual => False, By => Bland,
                Name => "circle" & Number'Image);
      end loop;
   end Test_Circles;

   --  Rows and columns that are nearly the same as those beside them, the
   --  Hilbert matrix. With the digits that the factors lose, their columns and
   --  rows do not always fit together. Both methods have to see this and to go
   --  on with new factors.
   procedure Test_Hilbert is
      N : constant := 22;

      procedure Try (Use_Dual : Boolean; Num_Seen : in out Natural) is
         Model    : Dense_Problem (N, N);
         S        : State (N, N);
         X, First : Vector (1 .. N) := [others => 0.0];
         Sum      : Long_Float;
         Stage    : Stage_Name := At_Start;
         Updates  : Natural := 0;
         Count    : Natural := 0;
         Ending   : Outcome;
      begin
         for J in X'Range loop
            X (J) := Long_Float (Int (0, 9));
            Model.Cost (J) := Long_Float (Int (-5, 9));
            if Chance (50) then
               Model.Upper (J) := 20.0;
            end if;
         end loop;
         for I in 1 .. N loop
            Sum := 0.0;
            for J in X'Range loop
               Model.A (I, J) := 1.0 / Long_Float (I + J - 1);
               Sum := Sum + Model.A (I, J) * X (J);
            end loop;
            Model.Row_Min (I) := Sum;
            Model.Row_Max (I) := (if Chance (50) then Sum else Sum + 1.0);
         end loop;
         Start (Model, S);
         for Pivots in 1 .. 50 * N loop
            Run (Model, S, Tolerance, Gap => 1.0E-7, Use_Dual => Use_Dual,
                 Max_Iterations => Pivots, First => First, Count => Count,
                 Ending => Ending);
            exit when Ending /= Stopped;
            Check (not S.Now.Is_Sure, "a Hilbert matrix: one chance only");
            if S.Now.Stage = (if Use_Dual then In_Dual else In_Primal)
              and then S.Now.Stage = Stage
              and then S.F.Num_Updates < Updates
              and then Updates < Basis.Max_Updates - 1
            then
               Num_Seen := Num_Seen + 1;
            end if;
            Stage := S.Now.Stage;
            Updates := S.F.Num_Updates;
         end loop;
         Check (Ending /= Stopped, "a Hilbert matrix: no end");
      end Try;

      Num_Dual, Num_Primal : Natural := 0;
   begin
      for Number in 1 .. (if Checks_Contracts then 1 else 30) loop
         Try (Use_Dual => True, Num_Seen => Num_Dual);
         Try (Use_Dual => False, Num_Seen => Num_Primal);
      end loop;
      Check (Checks_Contracts or else (Num_Dual > 0 and then Num_Primal > 0),
             "a Hilbert matrix: factors that do not fit stay");
   end Test_Hilbert;

   procedure Run is
   begin
      Seed (1);
      Test_Circles;
      Test_Hilbert;
      for Number in 1 .. (if Checks_Contracts then 40 else 1_000) loop
         Try (Number);
      end loop;
   end Run;

end Optimization.Simplex_Tests;
