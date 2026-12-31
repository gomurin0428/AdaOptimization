pragma Ada_2022;

with Optimization;
with Test_Support;

package body Sample_Problems is
   use Optimization;
   use Test_Support;

   No_Bound : constant := Infinity_Bound;

   function Small (Low, High : Integer) return Coeff_Float is
     (Coeff_Float (Int (Low, High)));

   function Small_Or_Zero (Percent : Natural) return Coeff_Float is
     (if Chance (Percent) then Small (-9, 9) else 0.0);

   procedure Clear (Answer : out Solution) is
   begin
      Answer.Status := Invalid_Model;
      Answer.Iterations := 0;
      Answer.Objective := 0.0;
      Answer.Dual_Bound := 0.0;
      Answer.X := [others => 0.0];
      Answer.Row_Dual := [others => 0.0];
      Answer.Farkas := [others => 0.0];
      Answer.Ray := [others => 0.0];
   end Clear;

   function Row_Value
     (A : Matrix; I : Positive; X : Vector) return Long_Float
   is
      Sum : Long_Float := 0.0;
   begin
      for J in X'Range loop
         Sum := Sum + A (I, J) * X (J);
      end loop;
      return Sum;
   end Row_Value;

   ----------------
   -- Set_Random --
   ----------------

   procedure Set_Random (Model : out Dense_Problem) is
      Density : constant Natural := Int (20, 100);
      B       : Bound_Float;
   begin
      Model.Sense := (if Chance (50) then Minimize else Maximize);
      for J in 1 .. Model.Num_Vars loop
         Model.Cost (J) := Small (-9, 9);
         Model.Lower (J) :=
           (case Int (0, 5) is
              when 0      => -No_Bound,
              when 1      => Small (-9, 0),
              when others => 0.0);
         Model.Upper (J) := (if Chance (25) then Small (0, 20) else No_Bound);
         for I in 1 .. Model.Num_Rows loop
            Model.A (I, J) := Small_Or_Zero (Density);
         end loop;
      end loop;
      for I in 1 .. Model.Num_Rows loop
         B := Small (-5, 30);
         case Int (0, 4) is
            when 0      =>
               Model.Row_Min (I) := B;
               Model.Row_Max (I) := B;
            when 1      =>
               Model.Row_Min (I) := B;
               Model.Row_Max (I) := No_Bound;
            when 2      =>
               Model.Row_Min (I) := B;
               Model.Row_Max (I) := B + Small (0, 9);
            when others =>
               Model.Row_Min (I) := -No_Bound;
               Model.Row_Max (I) := B;
         end case;
      end loop;
   end Set_Random;

   -----------------
   -- Set_Planted --
   -----------------

   --  Everything but the costs: Gradient is what they must be at Answer.X if
   --  there is no quadratic term. The first variable is between its bounds
   --  and in every row.
   procedure Set_Constraints
     (Model    : out Dense_Problem;
      Answer   : out Solution;
      Gradient : out Vector)
   is
      Value : Bound_Float;
   begin
      Clear (Answer);
      Model.Sense := Minimize;
      Model.Cost := [others => 0.0];
      for J in 1 .. Model.Num_Vars loop
         Gradient (J) := 0.0;
         Model.Lower (J) := (if Chance (70) then 0.0 else Small (-9, 9));
         Model.Upper (J) := No_Bound;
         if J = 1 or else Chance (50) then
            Answer.X (J) := Model.Lower (J) + Small (1, 9);
            if Chance (30) then
               Model.Upper (J) := Answer.X (J) + Small (1, 9);
            elsif Chance (30) then
               Model.Lower (J) := -No_Bound;
            end if;
         elsif Chance (70) then
            Answer.X (J) := Model.Lower (J);
            Gradient (J) := Small (1, 9);
         else
            Model.Upper (J) := Model.Lower (J) + Small (1, 9);
            Answer.X (J) := Model.Upper (J);
            Gradient (J) := Small (-9, -1);
         end if;
      end loop;

      for I in 1 .. Model.Num_Rows loop
         Model.A (I, 1) := Small (1, 9) * (if Chance (50) then 1.0 else -1.0);
         for J in 2 .. Model.Num_Vars loop
            Model.A (I, J) := Small_Or_Zero (70);
         end loop;
         Value := Row_Value (Model.A, I, Answer.X);
         Model.Row_Min (I) := -No_Bound;
         Model.Row_Max (I) := No_Bound;
         case Int (0, 4) is
            when 0      =>
               Model.Row_Min (I) := Value;
               Model.Row_Max (I) := Value;
               Answer.Row_Dual (I) :=
                 Small (1, 5) * (if Chance (50) then 1.0 else -1.0);
            when 1      =>
               Model.Row_Min (I) := Value;
               Answer.Row_Dual (I) := Small (1, 5);
            when 2      =>
               Model.Row_Max (I) := Value;
               Answer.Row_Dual (I) := Small (-5, -1);
            when others =>
               Model.Row_Min (I) := Value - Small (1, 9);
               Model.Row_Max (I) := Value + Small (1, 9);
         end case;
         for J in 1 .. Model.Num_Vars loop
            Gradient (J) := Gradient (J)
              + Model.A (I, J) * Answer.Row_Dual (I);
         end loop;
      end loop;
   end Set_Constraints;

   procedure Set_Planted (Model : out Dense_Problem; Answer : out Solution)
   is
      Gradient : Vector (1 .. Model.Num_Vars);
   begin
      Set_Constraints (Model, Answer, Gradient);
      for J in 1 .. Model.Num_Vars loop
         Model.Cost (J) := Gradient (J);
      end loop;
      if Chance (50) then
         Model.Sense := Maximize;
         for J in 1 .. Model.Num_Vars loop
            Model.Cost (J) := -Model.Cost (J);
         end loop;
         for I in 1 .. Model.Num_Rows loop
            Answer.Row_Dual (I) := -Answer.Row_Dual (I);
         end loop;
      end if;
   end Set_Planted;

   procedure Set_Convex (Q : out Matrix; Rank : Dimension) is
      Row : Vector (Q'Range (1));
   begin
      Q := [others => [others => 0.0]];
      for K in 1 .. Rank loop
         for J in Row'Range loop
            Row (J) := (if Chance (60) then Small (-3, 3) else 0.0);
         end loop;
         for I in Row'Range loop
            for J in Row'Range loop
               Q (I, J) := Q (I, J) + Row (I) * Row (J);
            end loop;
         end loop;
      end loop;
   end Set_Convex;

   procedure Set_Planted
     (Model  : out Quadratic_Problem;
      Answer : out Solution;
      Rank   : Dimension)
   is
      Gradient : Vector (1 .. Model.Num_Vars);
   begin
      Set_Constraints (Model.Linear, Answer, Gradient);
      Set_Convex (Model.Q, Rank);
      for J in 1 .. Model.Num_Vars loop
         Model.Linear.Cost (J) :=
           Gradient (J) - Row_Value (Model.Q, J, Answer.X);
      end loop;
   end Set_Planted;

   --------------------
   -- Set_Infeasible --
   --------------------

   procedure Set_Infeasible (Model : out Dense_Problem; Answer : out Solution)
   is
      M   : constant Index := Model.Num_Rows;
      Y   : Vector (1 .. M);
      Sum : Long_Float;
   begin
      Clear (Answer);
      Set_Random (Model);
      --  A sum of rows A * X <= Row_Max with the weights Y says that a sum
      --  of variables of zero or more is negative.
      for J in 1 .. Model.Num_Vars loop
         Model.Lower (J) := 0.0;
         Model.Upper (J) := Long_Float'Max (0.0, Model.Upper (J));
      end loop;
      Y (M) := 1.0;
      for I in 1 .. M loop
         if I < M then
            Y (I) := Small (0, 3);
         end if;
         Model.Row_Min (I) := -No_Bound;
         Model.Row_Max (I) := Small (-9, 20);
         Answer.Farkas (I) := -Y (I);
      end loop;
      for J in 1 .. Model.Num_Vars loop
         Sum := 0.0;
         for I in 1 .. M - 1 loop
            Sum := Sum + Y (I) * Model.A (I, J);
         end loop;
         Model.A (M, J) := Small (0, 3) - Sum;
      end loop;
      Sum := 0.0;
      for I in 1 .. M - 1 loop
         Sum := Sum + Y (I) * Model.Row_Max (I);
      end loop;
      Model.Row_Max (M) := Small (-5, -1) - Sum;
      Answer.Status := Infeasible_Verified;
   end Set_Infeasible;

   -------------------
   -- Set_Unbounded --
   -------------------

   procedure Set_Unbounded (Model : out Dense_Problem; Answer : out Solution)
   is
      Gradient : Vector (1 .. Model.Num_Vars);
      Change   : Long_Float;
      Gain     : Long_Float := 0.0;
   begin
      Set_Constraints (Model, Answer, Gradient);
      Answer.Row_Dual := [others => 0.0];
      for J in 1 .. Model.Num_Vars loop
         Model.Cost (J) := Small (-9, 9);
         Answer.Ray (J) := (if J = 1 then 1.0 else Small (0, 2));
         if Answer.Ray (J) > 0.0 then
            Model.Upper (J) := No_Bound;
            Gain := Gain + Model.Cost (J) * Answer.Ray (J);
         end if;
      end loop;
      Model.Cost (1) := Model.Cost (1) - Gain - Small (1, 5);
      for I in 1 .. Model.Num_Rows loop
         Change := Row_Value (Model.A, I, Answer.Ray);
         if Change > 0.0 then
            Model.Row_Max (I) := No_Bound;
         elsif Change < 0.0 then
            Model.Row_Min (I) := -No_Bound;
         end if;
      end loop;
      Answer.Status := Unbounded_Verified;
   end Set_Unbounded;

end Sample_Problems;
