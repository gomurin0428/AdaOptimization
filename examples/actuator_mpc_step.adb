pragma Ada_2022;

with Ada.Real_Time;
with Ada.Text_IO;
with Optimization.QP;

--  Model predictive control of a linear axis: a motor with a limited force
--  moves a carriage to a target, and the speed must stay within a limit. At
--  every sampling instant a quadratic program plans the next Horizon
--  forces; the first of them is applied, and the plan is made again.
--
--  Position and speed after step K are linear in the forces before it, so
--  that the forces are the only variables: a dense problem with one row for
--  each speed. The matrix of the rows does not change, and each solution
--  starts from the one before.
procedure Actuator_MPC_Step is
   use Ada.Text_IO;
   use Optimization;

   Horizon     : constant := 15;
   Period      : constant := 0.02;       --  s
   Inverse     : constant := 1.0 / 2.5;  --  1 / mass in kg
   Max_Force   : constant := 12.0;       --  N
   Max_Speed   : constant := 0.8;        --  m / s
   Target      : constant := 0.5;        --  m
   Speed_Price : constant := 0.01;
   Force_Price : constant := 1.0E-5;

   --  What force J adds to speed and position after step K >= J
   function To_Speed (K, J : Positive) return Long_Float is
     (if J <= K then Period * Inverse else 0.0);
   function To_Position (K, J : Positive) return Long_Float is
     (if J <= K
      then Period ** 2 * Inverse * (Long_Float (K - J) + 0.5) else 0.0);

   Model  : QP.Quadratic_Problem (Num_Vars => Horizon, Num_Rows => Horizon);
   Work   : QP.Workspace (Num_Vars => Horizon, Num_Rows => Horizon);
   Result : QP.Solve_Result (Num_Vars => Horizon, Num_Rows => Horizon);

   Position, Speed : Long_Float := 0.0;

   --  Costs and bounds for the present position and speed
   procedure Set_State is
      Gap : Long_Float;
   begin
      Model.Linear.Cost := [others => 0.0];
      for K in 1 .. Horizon loop
         Gap := Position + Long_Float (K) * Period * Speed - Target;
         for J in 1 .. K loop
            Model.Linear.Cost (J) := Model.Linear.Cost (J)
              + Gap * To_Position (K, J)
              + Speed_Price * Speed * To_Speed (K, J);
         end loop;
         Model.Linear.Row_Min (K) := -Max_Speed - Speed;
         Model.Linear.Row_Max (K) := Max_Speed - Speed;
      end loop;
   end Set_State;

   use type Ada.Real_Time.Time;
   use type Ada.Real_Time.Time_Span;
   Start         : Ada.Real_Time.Time;
   Elapsed       : Ada.Real_Time.Time_Span;
   Longest       : Ada.Real_Time.Time_Span := Ada.Real_Time.Time_Span_Zero;
   Most_Steps    : Natural := 0;
   Highest_Speed : Long_Float := 0.0;
   Force         : Long_Float;
begin
   --  The parts that stay the same
   for I in 1 .. Horizon loop
      for J in 1 .. Horizon loop
         for K in 1 .. Horizon loop
            Model.Q (I, J) := Model.Q (I, J)
              + To_Position (K, I) * To_Position (K, J)
              + Speed_Price * To_Speed (K, I) * To_Speed (K, J);
         end loop;
         Model.Linear.A (I, J) := To_Speed (I, J);
      end loop;
      Model.Q (I, I) := Model.Q (I, I) + Force_Price;
   end loop;
   Model.Linear.Lower := [others => -Max_Force];
   Model.Linear.Upper := [others => Max_Force];

   for Instant in 0 .. 79 loop
      Set_State;
      Start := Ada.Real_Time.Clock;
      if Instant = 0 then
         QP.Solve (Model, Work, Result, Max_Iterations => 200);
      else
         QP.Solve_Again (Model, Work, Result, Max_Iterations => 200);
      end if;
      Elapsed := Ada.Real_Time.Clock - Start;
      if Elapsed > Longest then
         Longest := Elapsed;
      end if;
      Most_Steps := Natural'Max (Most_Steps, Result.Iterations);

      --  An answer that is not proved is not used: the brake is safe.
      if Result.Status = Optimal_Verified then
         Force := Result.X (1);
      else
         Force := Long_Float'Max
           (-Max_Force,
            Long_Float'Min (Max_Force, -Speed / (Period * Inverse)));
         Put_Line ("instant" & Instant'Image & ": " & Result.Status'Image);
      end if;

      if Instant mod 10 = 0 then
         Put_Line
           ("t =" & Integer'Image (Instant * 20) & " ms: position"
            & Integer'Image (Integer (Position * 1000.0)) & " mm, speed"
            & Integer'Image (Integer (Speed * 1000.0)) & " mm/s, force"
            & Integer'Image (Integer (Force * 1000.0)) & " mN,"
            & Result.Iterations'Image & " steps");
      end if;
      Position :=
        Position + Period * Speed + 0.5 * Period ** 2 * Inverse * Force;
      Speed := Speed + Period * Inverse * Force;
      Highest_Speed := Long_Float'Max (Highest_Speed, Speed);
   end loop;
   Put_Line ("at the end: position"
             & Integer'Image (Integer (Position * 1_000_000.0))
             & " um; the highest speed was"
             & Integer'Image (Integer (Highest_Speed * 1000.0)) & " mm/s");
   Put_Line
     ("at most" & Most_Steps'Image & " steps and"
      & Duration'Image (Ada.Real_Time.To_Duration (Longest) * 1000)
      & " ms for an instant");
end Actuator_MPC_Step;
