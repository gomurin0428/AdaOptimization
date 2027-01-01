pragma Ada_2022;

with Ada.Real_Time;
with Ada.Text_IO;
with Optimization.Flow;
with Optimization.Types;

--  A pick-and-place machine: cameras have found parts on a tray, and each of
--  the heads is to pick one of them. Which head takes which part, so that all
--  of them together travel the least?
--
--  Positions are whole micrometres, so that the answer is exact: no other
--  assignment has a smaller total, and the prices that come with it prove
--  that.
procedure Vision_Head_Assignment is
   use Ada.Text_IO;
   use Optimization.Types;

   Num_Heads : constant := 64;
   Num_Parts : constant := 64;

   type Micrometres is range 0 .. 1_000_000;

   type Point is record
      X, Y : Micrometres;
   end record;

   --  Heads in eight rows of eight, 40 mm apart
   function Head_Position (Head : Positive) return Point is
     ((X => 40_000 * Micrometres (1 + (Head - 1) mod 8),
       Y => 40_000 * Micrometres (1 + (Head - 1) / 8)));

   --  Where the cameras might have seen a part
   function Part_Position (Part : Positive) return Point is
     ((X => Micrometres ((Part * 7_919_317 + 15_485) mod 400_000),
       Y => Micrometres ((Part * 3_571_213 + 32_452) mod 400_000)));

   --  The two axes of the gantry move one after the other.
   function Way (From, To : Point) return Cost_Value is
     (abs (Cost_Value (From.X) - Cost_Value (To.X))
      + abs (Cost_Value (From.Y) - Cost_Value (To.Y)));

   Cost   : constant Cost_Matrix (1 .. Num_Heads, 1 .. Num_Parts) :=
     [for Head in 1 .. Num_Heads =>
        [for Part in 1 .. Num_Parts =>
             Way (Head_Position (Head), Part_Position (Part))]];
   Work   : Optimization.Flow.Assignment_Workspace (Num_Parts);
   Answer : Assignment (Num_Heads, Num_Parts);

   --  The nearest free part for one head after the other, for comparison
   function Greedy_Total return Int64 is
      Taken : Flag_Vector (1 .. Num_Parts) := [others => False];
      Total : Int64 := 0;
      Best  : Natural;
   begin
      for Head in 1 .. Num_Heads loop
         Best := 0;
         for Part in 1 .. Num_Parts loop
            if not Taken (Part)
              and then (Best = 0 or else Cost (Head, Part) < Cost (Head, Best))
            then
               Best := Part;
            end if;
         end loop;
         Taken (Best) := True;
         Total := Total + Cost (Head, Best);
      end loop;
      return Total;
   end Greedy_Total;

   use type Ada.Real_Time.Time;
   Start   : Ada.Real_Time.Time;
   Elapsed : Ada.Real_Time.Time_Span;
   Bound   : Int64 := 0;
begin
   Start := Ada.Real_Time.Clock;
   Optimization.Flow.Solve_Assignment (Cost, Work, Answer);
   Elapsed := Ada.Real_Time.Clock - Start;

   for Head in 1 .. 8 loop
      Put_Line
        ("head" & Head'Image & " takes part" & Answer.Col_Of (Head)'Image
         & ":" & Cost (Head, Answer.Col_Of (Head))'Image & " um");
   end loop;
   Put_Line ("... and so on for" & Integer'Image (Num_Heads - 8) & " more");

   --  Each part has a price. What a head's own part costs above its price is
   --  the least that any part costs that head above the price, so that no
   --  assignment can be cheaper than the sum of these amounts and prices.
   for Head in 1 .. Num_Heads loop
      Bound := Bound + Answer.Row_Price (Head);
   end loop;
   for Part in 1 .. Num_Parts loop
      Bound := Bound + Answer.Col_Price (Part);
   end loop;
   Put_Line ("total        :" & Answer.Total'Image & " um");
   Put_Line ("proved bound :" & Bound'Image & " um");
   Put_Line ("nearest first:" & Greedy_Total'Image & " um");
   Put_Line
     ("solved in"
      & Duration'Image (Ada.Real_Time.To_Duration (Elapsed) * 1000) & " ms");
end Vision_Head_Assignment;
