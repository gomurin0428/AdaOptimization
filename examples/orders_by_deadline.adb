pragma Ada_2022;

with Ada.Real_Time;
with Ada.Text_IO;
with Optimization.MIP;
with Optimization.Types;

--  A workshop has more orders than hours. Which of them should it take? The
--  customers wait for an answer, so it has to be there after 20 ms, as good
--  as it is by then. Later, when nobody waits, the same search goes on to the
--  end.
procedure Orders_By_Deadline is
   use Ada.Real_Time;
   use Ada.Text_IO;
   use Optimization;
   use Optimization.MIP;
   use Optimization.Types;

   Num_Orders   : constant := 50;
   Num_Machines : constant := 5;

   Model  : Mixed_Problem (Num_Vars => Num_Orders, Num_Rows => Num_Machines);
   Work   : Workspace (Num_Orders, Num_Machines, Max_Nodes => Num_Orders + 1);
   Result : Mixed_Solution (Num_Orders);

   --  The same orders in each run, without a library for random numbers
   Seed : Natural := 12_345;

   function Any_Of (Low, High : Natural) return Long_Float is
   begin
      Seed := (Seed * 1_103 + 377) mod 65_521;
      return Long_Float (Low + Seed mod (High - Low + 1));
   end Any_Of;

   procedure Put_Answer (Title : String; Start : Time) is
      Spent : constant Duration := To_Duration (Clock - Start);
   begin
      Put (Title & Integer'Image (Integer (Spent * 1_000)) & " ms: ");
      if Result.Status in Optimal_Verified | Feasible_Suboptimal then
         --  No choice of orders is worth more than Dual_Bound: that is proved
         --  after every part of the search.
         Put_Line
           ("orders worth" & Integer'Image (Integer (Result.Objective))
            & ", and no more than"
            & Integer'Image
                (Integer (Long_Float'Floor (Result.Dual_Bound + 1.0E-6)))
            & " would be possible");
      else
         Put_Line (Result.Status'Image);
      end if;
   end Put_Answer;

   Start    : Time;
   Deadline : Time;
   Parts    : Positive := 1;
begin
   Model.Linear.Sense := Maximize;
   Model.Is_Integer := [others => True];
   Model.Linear.Upper := [others => 1.0];
   for J in 1 .. Num_Orders loop
      Model.Linear.Cost (J) := Any_Of (100, 999);
      for I in 1 .. Num_Machines loop
         Model.Linear.A (I, J) := Any_Of (1, 40);
      end loop;
   end loop;
   Model.Linear.Row_Max := [others => 320.0];      --  hours of each machine

   --  After every 100 steps, a look at the clock. It could as well be a flag
   --  that another task sets.
   Start := Clock;
   Deadline := Start + Milliseconds (20);
   Solve (Model, Work, Result, Max_Solves => 100, Max_Iterations => 100);
   while Is_Stopped (Work) and then Clock < Deadline loop
      Continue (Model, Work, Result, Max_Solves => 100, Max_Iterations => 100);
      Parts := Parts + 1;
   end loop;
   Put_Answer ("after" & Parts'Image & " parts and", Start);

   --  The workspace still has the search as it was.
   Continue (Model, Work, Result, Max_Solves => 10_000_000);
   Put_Answer ("in the end, after", Start);
end Orders_By_Deadline;
