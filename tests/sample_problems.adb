pragma Ada_2022;

with Optimization.LP;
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
         Answer.Objective := Answer.Objective + Gradient (J) * Answer.X (J);
      end loop;
      if Chance (50) then
         Model.Sense := Maximize;
         Answer.Objective := -Answer.Objective;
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

   --------------
   -- Set_Hard --
   --------------

   --  A digit times a power of ten of up to 10.0 ** Size
   function Sized (Size : Natural) return Long_Float is
     (Long_Float (Int (0, 9)) * 10.0 ** Int (0, Size));

   --  Everything but the costs, as in Set_Constraints
   procedure Set_Hard_Constraints
     (Model    : out Dense_Problem;
      Answer   : out Solution;
      Gradient : out Vector)
   is
      A_Size  : constant Natural := Int (0, 3);
      X_Size  : constant Natural := Int (0, 6);
      Y_Size  : constant Natural := Int (0, 4);
      Density : constant Natural := Int (30, 100);
      Value   : Long_Float;
   begin
      Clear (Answer);
      Model.Sense := Minimize;
      Model.Cost := [others => 0.0];
      for J in 1 .. Model.Num_Vars loop
         Gradient (J) := 0.0;
         Model.Lower (J) := 0.0;
         Model.Upper (J) := No_Bound;
         if Chance (50) then
            Gradient (J) := Sized (Y_Size);
         else
            Answer.X (J) := Sized (X_Size);
            case Int (0, 3) is
               when 0      =>
                  Model.Lower (J) := -No_Bound;
               when 1      =>
                  Model.Upper (J) := Answer.X (J);
                  Gradient (J) := -Sized (Y_Size);
               when others =>
                  null;
            end case;
         end if;
      end loop;

      for I in 1 .. Model.Num_Rows loop
         for J in 1 .. Model.Num_Vars loop
            Model.A (I, J) :=
              (if Chance (Density)
               then Sized (A_Size) * (if Chance (50) then 1.0 else -1.0)
               else 0.0);
         end loop;
         Value := Row_Value (Model.A, I, Answer.X);
         Model.Row_Min (I) := -No_Bound;
         Model.Row_Max (I) := No_Bound;
         case Int (0, 4) is
            when 0 | 1  =>
               Model.Row_Min (I) := Value;
               Model.Row_Max (I) := Value;
               Answer.Row_Dual (I) :=
                 Sized (Y_Size) * (if Chance (50) then 1.0 else -1.0);
            when 2      =>
               Model.Row_Min (I) := Value;
               Answer.Row_Dual (I) := Sized (Y_Size);
            when 3      =>
               Model.Row_Max (I) := Value;
               Answer.Row_Dual (I) := -Sized (Y_Size);
            when others =>
               Model.Row_Min (I) := Value - Sized (X_Size) - 1.0;
               Model.Row_Max (I) := Value + Sized (X_Size) + 1.0;
         end case;
         for J in 1 .. Model.Num_Vars loop
            Gradient (J) := Gradient (J)
              + Model.A (I, J) * Answer.Row_Dual (I);
         end loop;
      end loop;
   end Set_Hard_Constraints;

   procedure Set_Hard (Model : out Dense_Problem; Answer : out Solution) is
      Gradient : Vector (1 .. Model.Num_Vars);
   begin
      Set_Hard_Constraints (Model, Answer, Gradient);
      for J in Gradient'Range loop
         Model.Cost (J) := Gradient (J);
         Answer.Objective := Answer.Objective + Gradient (J) * Answer.X (J);
      end loop;
   end Set_Hard;

   procedure Set_Hard (Model : out Quadratic_Problem; Answer : out Solution)
   is
      Size     : constant Natural := Int (0, 1);
      Unit     : constant Long_Float := 2.0 ** Int (-8, 0);
      Gradient : Vector (1 .. Model.Num_Vars);
      Row      : Vector (1 .. Model.Num_Vars);
      Value    : Long_Float;
   begin
      Set_Hard_Constraints (Model.Linear, Answer, Gradient);
      Model.Q := [others => [others => 0.0]];
      for K in 1 .. Int (0, Model.Num_Vars) loop
         for J in Row'Range loop
            Row (J) :=
              (if Chance (60)
               then Sized (Size) * (if Chance (50) then 1.0 else -1.0)
               else 0.0);
         end loop;
         for I in Row'Range loop
            for J in Row'Range loop
               Model.Q (I, J) := Model.Q (I, J) + Unit * Row (I) * Row (J);
            end loop;
         end loop;
      end loop;
      for J in Gradient'Range loop
         Value := Row_Value (Model.Q, J, Answer.X);
         Model.Linear.Cost (J) := Gradient (J) - Value;
         Answer.Objective := Answer.Objective
           + (Gradient (J) - 0.5 * Value) * Answer.X (J);
      end loop;
   end Set_Hard;

   -----------------
   -- Set_Control --
   -----------------

   --  Everything but the objective: no bounds, and the rows. The first step
   --  starts at zero.
   procedure Set_Steps
     (Model : out Quadratic_Problem; A : Matrix; B : Coeff_Vector)
   is
      First : Index;
      State : Index;
   begin
      Model.Q := [others => [others => 0.0]];
      Model.Linear.Sense := Minimize;
      Model.Linear.Cost := [others => 0.0];
      Model.Linear.Lower := [others => -No_Bound];
      Model.Linear.Upper := [others => No_Bound];
      Model.Linear.A := [others => [others => 0.0]];
      Model.Linear.Row_Min := [others => 0.0];
      Model.Linear.Row_Max := [others => 0.0];
      for I in 1 .. Model.Num_Rows loop
         First := (I - 1) / 2 * 3 + 1;
         State := (I - 1) mod 2 + 1;
         Model.Linear.A (I, First + State - 1) := 1.0;
         Model.Linear.A (I, First + 2) := -B (State);
         if First > 1 then
            Model.Linear.A (I, First - 3) := -A (State, 1);
            Model.Linear.A (I, First - 2) := -A (State, 2);
         end if;
      end loop;
   end Set_Steps;

   --  From -1.0 to 1.0
   function Any_Part return Long_Float is (2.0 * Real - 1.0);

   procedure Set_Control (Model : out Quadratic_Problem) is
      Input_Cost : constant Coeff_Float := 10.0 ** Int (-3, 1);
      A          : Matrix (1 .. 2, 1 .. 2);
      B          : Coeff_Vector (1 .. 2);
      Sizes      : Long_Float;
   begin
      --  The sizes in a row of A have a sum of 0.9 at most.
      for I in 1 .. 2 loop
         A (I, 1) := Any_Part;
         A (I, 2) := Any_Part;
         Sizes := Long_Float'Max (0.1, abs A (I, 1) + abs A (I, 2));
         A (I, 1) := 0.6 * A (I, 1) / Sizes;
         A (I, 2) := 0.6 * A (I, 2) / Sizes;
         A (I, I) := A (I, I) + 0.3;
         B (I) := Any_Part;
      end loop;
      Set_Steps (Model, A, B);
      for J in 1 .. Model.Num_Vars loop
         Model.Q (J, J) := (if J mod 3 = 0 then Input_Cost else 1.0);
      end loop;
      for I in 1 .. 2 loop
         Model.Linear.Row_Min (I) := Any_Part;
         Model.Linear.Row_Max (I) := Model.Linear.Row_Min (I);
      end loop;
   end Set_Control;

   procedure Set_Track (Model : out Quadratic_Problem) is
      Length     : constant := 0.1;  --  of a step
      Input_Cost : constant Coeff_Float := 10.0 ** Int (-3, 3);
      Place      : Long_Float := 0.0;
      Speed      : Long_Float := 0.0;
   begin
      Set_Steps (Model, A => [[1.0, Length], [0.0, 1.0]], B => [0.0, 1.0]);
      for J in 1 .. Model.Num_Vars loop
         case J mod 3 is
            when 1      =>
               Speed := Speed + 0.1 * Any_Part;
               Place := Place + Length * Speed;
               Model.Q (J, J) := 1.0;
               Model.Linear.Cost (J) := -Place - 0.1 * Any_Part;
            when 0      =>
               Model.Q (J, J) := Input_Cost;
            when others =>
               null;
         end case;
      end loop;
      for I in 1 .. 2 loop
         Model.Linear.Row_Min (I) := -No_Bound;
         Model.Linear.Row_Max (I) := No_Bound;
      end loop;
   end Set_Track;

   -----------------
   -- Set_Extreme --
   -----------------

   --  Plus or minus a power of ten
   function Power (Least, Greatest : Integer) return Bound_Float is
     ((if Chance (50) then -1.0 else 1.0) * 10.0 ** Int (Least, Greatest));

   procedure Set_Extreme (Model : out Dense_Problem) is
      Density : constant Natural := Int (20, 100);
      Least   : constant Integer := Int (-15, 15);
      B       : Bound_Float;
   begin
      Model.Sense := (if Chance (50) then Minimize else Maximize);
      for J in 1 .. Model.Num_Vars loop
         Model.Cost (J) := (if Chance (50) then Power (-15, 15) else 0.0);
         Model.Lower (J) :=
           (if Chance (50) then 0.0
            elsif Chance (30) then -(10.0 ** Int (-15, 29))
            else -No_Bound);
         Model.Upper (J) :=
           (if Chance (20) then 10.0 ** Int (-15, 29) else No_Bound);
         for I in 1 .. Model.Num_Rows loop
            Model.A (I, J) :=
              (if Chance (Density) then Power (Least, 15) else 0.0);
         end loop;
      end loop;
      for I in 1 .. Model.Num_Rows loop
         B := Power (-15, 28);
         Model.Row_Min (I) := (if Chance (50) then B else -No_Bound);
         Model.Row_Max (I) :=
           (case Int (0, 3) is
              when 0      => No_Bound,
              when 1      => B,
              when others => B + 10.0 ** Int (-15, 28));
      end loop;
   end Set_Extreme;

   procedure Set_Extreme (Model : out Quadratic_Problem) is
      Root : Vector (1 .. Model.Num_Vars);
   begin
      Set_Extreme (Model.Linear);
      Model.Linear.Sense := Minimize;
      for V of Root loop
         V := (if Chance (50) then Power (-7, 7) else 0.0);
      end loop;
      for I in Root'Range loop
         for J in Root'Range loop
            Model.Q (I, J) := Root (I) * Root (J);
         end loop;
         if Chance (30) then
            Model.Q (I, I) := Model.Q (I, I) + 10.0 ** Int (-15, 14);
         end if;
      end loop;
   end Set_Extreme;

   ------------------
   -- Change_Units --
   ------------------

   function Other_Unit return Long_Float is (2.0 ** Int (-10, 10));

   procedure Divide (Low, High : in out Bound_Float; Unit : Long_Float) is
   begin
      if Has_Lower (Low) then
         Low := Low / Unit;
      end if;
      if Has_Upper (High) then
         High := High / Unit;
      end if;
   end Divide;

   procedure Change_Units (Model : in out Dense_Problem; Units : out Vector)
   is
      Unit : Long_Float;
   begin
      for J in Units'Range loop
         Unit := Other_Unit;
         Units (J) := Unit;
         Model.Cost (J) := Model.Cost (J) * Unit;
         Divide (Model.Lower (J), Model.Upper (J), Unit);
         for I in 1 .. Model.Num_Rows loop
            Model.A (I, J) := Model.A (I, J) * Unit;
         end loop;
      end loop;
      for I in 1 .. Model.Num_Rows loop
         Unit := Other_Unit;
         Divide (Model.Row_Min (I), Model.Row_Max (I), Unit);
         for J in Units'Range loop
            Model.A (I, J) := Model.A (I, J) / Unit;
         end loop;
      end loop;
   end Change_Units;

   procedure Change_Units (Model : in out Dense_Problem) is
      Unused_Units : Vector (1 .. Model.Num_Vars);
   begin
      Change_Units (Model, Unused_Units);
   end Change_Units;

   procedure Change_Units (Model : in out Quadratic_Problem) is
      Units : Vector (1 .. Model.Num_Vars);
   begin
      Change_Units (Model.Linear, Units);
      for I in Units'Range loop
         for J in Units'Range loop
            Model.Q (I, J) := Model.Q (I, J) * Units (I) * Units (J);
         end loop;
      end loop;
   end Change_Units;

   -----------------
   -- Turn_Around --
   -----------------

   procedure Turn_Around (Model : in out Dense_Problem; Signs : out Vector) is
      Low : Bound_Float;
   begin
      for J in Signs'Range loop
         Signs (J) := (if Chance (50) then 1.0 else -1.0);
         if Signs (J) < 0.0 then
            Model.Cost (J) := -Model.Cost (J);
            Low := Model.Lower (J);
            Model.Lower (J) := -Model.Upper (J);
            Model.Upper (J) := -Low;
            for I in 1 .. Model.Num_Rows loop
               Model.A (I, J) := -Model.A (I, J);
            end loop;
         end if;
      end loop;
   end Turn_Around;

   procedure Turn_Around (Model : in out Dense_Problem) is
      Unused_Signs : Vector (1 .. Model.Num_Vars);
   begin
      Turn_Around (Model, Unused_Signs);
   end Turn_Around;

   procedure Turn_Around (Model : in out Quadratic_Problem) is
      Signs : Vector (1 .. Model.Num_Vars);
   begin
      Turn_Around (Model.Linear, Signs);
      for I in Signs'Range loop
         for J in Signs'Range loop
            Model.Q (I, J) := Model.Q (I, J) * Signs (I) * Signs (J);
         end loop;
      end loop;
   end Turn_Around;

   --------------------
   -- Set_Far_Bounds --
   --------------------

   procedure Set_Far_Bounds (Model : in out Dense_Problem) is
      procedure Set_Other (Low, High : in out Bound_Float) is
      begin
         if Has_Lower (Low) and then not Has_Upper (High) then
            High := 10.0 ** Int (6, 19);
         elsif Has_Upper (High) and then not Has_Lower (Low) then
            Low := -(10.0 ** Int (6, 19));
         end if;
      end Set_Other;
   begin
      for J in 1 .. Model.Num_Vars loop
         Set_Other (Model.Lower (J), Model.Upper (J));
      end loop;
      for I in 1 .. Model.Num_Rows loop
         Set_Other (Model.Row_Min (I), Model.Row_Max (I));
      end loop;
   end Set_Far_Bounds;

   ------------
   -- Change --
   ------------

   procedure Change (Model : in out Dense_Problem) is
      M : constant Dimension := Model.Num_Rows;
      J : constant Index := Int (1, Model.Num_Vars);
      I : constant Dimension := (if M = 0 then 0 else Int (1, M));
   begin
      case Int (1, (if M = 0 then 3 else 5)) is
         when 1      => Model.Cost (J) := Small (-9, 9);
         when 2      =>
            Model.Lower (J) := Small (-5, 0);
            Model.Upper (J) := Small (0, 5);
         when 3      =>
            Model.Upper (J) := (if Chance (50) then No_Bound else 1.0E7);
         when 4      =>
            Model.Row_Max (I) :=
              Long_Float'Max (Model.Row_Min (I), Small (-9, 9));
         when others =>
            Model.Row_Min (I) :=
              Long_Float'Min (Model.Row_Max (I), Small (-9, 9));
      end case;
   end Change;

   ---------------
   -- Runs_Away --
   ---------------

   function Runs_Away
     (Model : Dense_Problem; Q : Matrix; Is_Empty : Boolean) return Boolean
   is
      N    : constant Index := Model.Num_Vars;
      M    : constant Dimension := Model.Num_Rows;
      Ways : Dense_Problem (N, M + 1 + N);
      Work : LP.Workspace (N, M + 1 + N);
      Best : LP.Solve_Result (N, M + 1 + N);

      --  1.0 or -1.0 if only the other side has a bound
      function Side (Low, High : Bound_Float) return Long_Float is
        (if Has_Lower (Low) = Has_Upper (High) then 0.0
         elsif Has_Lower (Low) then 1.0
         else -1.0);

      procedure Keep (Low, High : Bound_Float; I : Index) is
      begin
         Ways.Row_Min (I) := (if Has_Lower (Low) then 0.0 else -No_Bound);
         Ways.Row_Max (I) := (if Has_Upper (High) then 0.0 else No_Bound);
      end Keep;
   begin
      --  The direction that leads farthest to such sides, with steps of at
      --  most one
      Ways.Sense := Maximize;
      for J in 1 .. N loop
         Ways.Lower (J) := (if Has_Lower (Model.Lower (J)) then 0.0 else -1.0);
         Ways.Upper (J) := (if Has_Upper (Model.Upper (J)) then 0.0 else 1.0);
         Ways.Cost (J) := Side (Model.Lower (J), Model.Upper (J));
         for I in 1 .. M loop
            Ways.A (I, J) := Model.A (I, J);
            Ways.Cost (J) := Ways.Cost (J)
              + Side (Model.Row_Min (I), Model.Row_Max (I)) * Model.A (I, J);
         end loop;
         Ways.A (M + 1, J) := (if Is_Empty then 0.0 else Model.Cost (J));
         for I in 1 .. N loop
            Ways.A (M + 1 + I, J) := Q (I, J);
         end loop;
      end loop;
      for I in 1 .. M loop
         Keep (Model.Row_Min (I), Model.Row_Max (I), I);
      end loop;
      for I in M + 1 .. M + 1 + N loop
         Keep (0.0, 0.0, I);
      end loop;
      LP.Solve (Ways, Work, Best);
      Check (Best.Status = Optimal_Verified,
             "no answer about the directions: " & Best.Status'Image);
      return Best.Objective > 1.0E-6;
   end Runs_Away;

   function Runs_Away
     (Model : Dense_Problem; Is_Empty : Boolean := False) return Boolean
   is
      Zero : constant Matrix (1 .. Model.Num_Vars, 1 .. Model.Num_Vars) :=
        [others => [others => 0.0]];
   begin
      return Runs_Away (Model, Zero, Is_Empty);
   end Runs_Away;

   function Runs_Away (Model : Quadratic_Problem) return Boolean is
     (Runs_Away (Model.Linear, Model.Q, Is_Empty => False));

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

   procedure Keep_Needed (Model : in out Dense_Problem; Farkas : Vector) is
   begin
      for I in 1 .. Model.Num_Rows loop
         if Farkas (I) = 0.0 then
            Model.Row_Max (I) := No_Bound;
            for J in 1 .. Model.Num_Vars loop
               Model.A (I, J) := 0.0;
            end loop;
         end if;
      end loop;
      for J in 1 .. Model.Num_Vars loop
         if (for all I in 1 .. Model.Num_Rows => Model.A (I, J) = 0.0) then
            Model.Lower (J) := 0.0;
            Model.Upper (J) := 0.0;
         end if;
      end loop;
   end Keep_Needed;

   procedure Set_Nearly_Infeasible
     (Model : out Dense_Problem; Slack : Long_Float)
   is
      M      : constant Index := Model.Num_Rows;
      Answer : Solution (Model.Num_Vars, M);
      Sum    : Long_Float := 0.0;
   begin
      Set_Planted (Model, Answer);
      for J in 1 .. Model.Num_Vars loop
         Model.A (M, J) := 0.0;
         for I in 1 .. M - 1 loop
            Model.A (M, J) := Model.A (M, J) - Model.A (I, J);
         end loop;
      end loop;
      for I in 1 .. M - 1 loop
         if not Has_Upper (Model.Row_Max (I)) then
            Model.Row_Max (I) := Small (0, 40);
         end if;
         Model.Row_Max (I) :=
           Long_Float'Max (Model.Row_Min (I), Model.Row_Max (I));
         Sum := Sum - Model.Row_Max (I);
      end loop;
      Model.Row_Min (M) := -No_Bound;
      Model.Row_Max (M) := Sum + Slack;
   end Set_Nearly_Infeasible;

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
         Answer.Ray (J) :=
           (if J > 1 then Small (-2, 2) elsif Chance (50) then 1.0 else -1.0);
         if Answer.Ray (J) > 0.0 then
            Model.Upper (J) := No_Bound;
         elsif Answer.Ray (J) < 0.0 then
            Model.Lower (J) := -No_Bound;
         end if;
         Gain := Gain + Model.Cost (J) * Answer.Ray (J);
      end loop;
      Model.Cost (1) :=
        Model.Cost (1) - Answer.Ray (1) * (Gain + Small (1, 5));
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

   procedure Set_Circle
     (Model : out Dense_Problem; Number : Circle; Best : out Long_Float)
   is
      Cost : constant Vector (1 .. 5) :=
        (case Number is
            when 1 => [-2.3, -2.15, 13.55, 0.4, 1.0],
            when 2 => [-2.0, 14.23, 1.12, -1.98, 0.46],
            when 3 => [-10.0, 57.0, 9.0, 24.0, 1.0]);
      A    : constant Matrix (1 .. 4, 1 .. 5) :=
        (case Number is
            when 1 => [[0.4, 0.2, -1.4, -0.2, 5.0],
                       [-7.8, -1.4, 7.8, 0.4, 0.15],
                       [0.15, 4.0, 0.15, 4.0, 1.0],
                       [0.0, 0.0, 0.0, 0.0, 0.0]],
            when 2 => [[-7.49, 7.96, 0.14, -1.54, 0.38],
                       [0.39, -1.47, 5.75, 0.18, -0.22],
                       [0.13, 0.15, 1.02, 3.72, 4.08],
                       [0.0, 0.0, 0.0, 0.0, 0.0]],
            when 3 => [[0.5, -5.5, -2.5, 9.0, 0.11],
                       [0.5, -1.5, -0.5, 1.0, 0.0],
                       [1.0, 0.0, 0.0, 0.0, 0.0],
                       [0.0, 0.18, 0.0, 0.11, 9.0]]);
   begin
      Model.Sense := Minimize;
      Model.Cost := [others => 0.0];
      Model.Lower := [others => 0.0];
      Model.Upper := [others => No_Bound];
      Model.A := [others => [others => 0.0]];
      for J in Cost'Range loop
         Model.Cost (J) := Cost (J);
         for I in A'Range (1) loop
            Model.A (I, J) := A (I, J);
         end loop;
      end loop;
      Model.Row_Min := [others => -No_Bound];
      Model.Row_Max :=
        [0.0, 0.0, (if Number = 3 then 1.0 else 10.0), 100.0];
      Best :=
        (case Number is
            when 1 => -2.1875, when 2 => -2.27202472952, when 3 => -1.0);
   end Set_Circle;

   procedure Fill (Answer : out Solution) is
   begin
      Answer.Status := Feasible_Suboptimal;
      Answer.Iterations := Natural'Last;
      Answer.Objective := 7.0;
      Answer.Dual_Bound := 7.0;
      Answer.X := [others => 7.0];
      Answer.Row_Dual := [others => 7.0];
      Answer.Farkas := [others => 7.0];
      Answer.Ray := [others => 7.0];
   end Fill;

   function Is_Clear
     (Sense : Optimization.Objective_Sense; Answer : Solution)
      return Boolean
   is
      function Is_Zero (Values : Vector) return Boolean is
        (for all Value of Values => Value = 0.0);
   begin
      return
        (if Answer.Status = Feasible_Suboptimal
         then Answer.Dual_Bound
           = (if Sense = Minimize then Finite_Float'First
              else Finite_Float'Last)
         else Answer.Status = Optimal_Verified
           or else (Answer.Objective = 0.0 and then Answer.Dual_Bound = 0.0))
        and then (Answer.Status = Optimal_Verified
                  or else Is_Zero (Answer.Row_Dual))
        and then (Answer.Status in Optimal_Verified | Feasible_Suboptimal
                                   | Unbounded_Verified
                  or else Is_Zero (Answer.X))
        and then (Answer.Status = Infeasible_Verified
                  or else Is_Zero (Answer.Farkas))
        and then (Answer.Status in Unbounded_Verified | Nonconvex_Objective
                  or else Is_Zero (Answer.Ray));
   end Is_Clear;

end Sample_Problems;
