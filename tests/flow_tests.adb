pragma Ada_2022;

with Optimization.Flow;
with Optimization.LP;
with Optimization.Types;
with Test_Support;

--  Assignments, network flows and transportation. The postconditions, which
--  run in this build, say that the prices prove each answer; here the totals
--  are compared with those of other methods.
package body Flow_Tests is
   use Optimization;
   use Optimization.Types;
   use Test_Support;

   function Cost_Between (Low, High : Integer) return Cost_Value is
     (Cost_Value (Int (Low, High)));

   -----------------
   -- Assignments --
   -----------------

   --  The least total over all assignments of the rows from Row on to columns
   --  that are not Taken
   function Least_Of_All
     (Cost : Cost_Matrix; Row : Positive; Taken : Flag_Vector) return Int64
   is
      Now  : Flag_Vector := Taken;
      Best : Int64 := Int64'Last;
      Rest : Int64;
   begin
      if Row > Cost'Last (1) then
         return 0;
      end if;
      for J in Cost'Range (2) loop
         if not Taken (J) then
            Now (J) := True;
            Rest := Least_Of_All (Cost, Row + 1, Now);
            Best := Int64'Min (Best, Cost (Row, J) + Rest);
            Now (J) := False;
         end if;
      end loop;
      return Best;
   end Least_Of_All;

   procedure Test_Assignments is
   begin
      for Number in 1 .. 200 loop
         declare
            Cols   : constant Index := Int (1, 6);
            Rows   : constant Dimension := Int (0, Cols);
            Size   : constant Positive := (if Chance (50) then 2 else 1000);
            Name   : constant String := "assignment" & Number'Image;
            Cost   : constant Cost_Matrix (1 .. Rows, 1 .. Cols) :=
              [for I in 1 .. Rows =>
                 [for J in 1 .. Cols => Cost_Between (-Size, Size)]];
            Work   : Flow.Assignment_Workspace (Cols);
            Answer : Assignment (Rows, Cols);
         begin
            Flow.Solve_Assignment (Cost, Work, Answer);
            Check
              (Answer.Total
                 = Least_Of_All (Cost, 1, Taken => [1 .. Cols => False]),
               Name & ": not the least total");
            Check
              ((for all I in 1 .. Rows =>
                  Answer.Row_Of (Answer.Col_Of (I)) = I),
               Name & ": two rows have the same column");
         end;
      end loop;

      --  The largest costs there are
      declare
         Cost   : Cost_Matrix (1 .. 12, 1 .. 14);
         Work   : Flow.Assignment_Workspace (14);
         Answer : Assignment (12, 14);
         Total  : Int64 := 0;
      begin
         for I in Cost'Range (1) loop
            for J in Cost'Range (2) loop
               Cost (I, J) := (if Chance (50) then Max_Cost else -Max_Cost);
            end loop;
         end loop;
         Flow.Solve_Assignment (Cost, Work, Answer);
         for I in 1 .. 12 loop
            Total := Total + Cost (I, Answer.Col_Of (I));
         end loop;
         Check (Answer.Total = Total, "an assignment with the largest costs");
      end;
   end Test_Assignments;

   -------------------
   -- Network flows --
   -------------------

   procedure Set_Random (Net : out Network) is
      A, B   : Index;
      Amount : Supply_Value;
      Size   : constant Positive := (if Chance (50) then 3 else 500);
      Low    : constant Integer := (if Chance (30) then -Size else 0);
   begin
      Net.Supply := [others => 0];
      for K in 1 .. Int (1, Net.Num_Nodes) loop
         A := Int (1, Net.Num_Nodes);
         B := Int (1, Net.Num_Nodes);
         Amount := Supply_Value (Int (0, 6));
         Net.Supply (A) := Net.Supply (A) + Amount;
         Net.Supply (B) := Net.Supply (B) - Amount;
      end loop;
      if Chance (5) then
         Net.Supply (1) := Net.Supply (1) + 1;
      end if;
      for A in 1 .. Net.Num_Arcs loop
         Net.From (A) := Int (1, Net.Num_Nodes);
         Net.To (A) := Int (1, Net.Num_Nodes);
         Net.Capacity (A) := Flow_Value (Int (0, 12));
         Net.Cost (A) := Cost_Between (Low, Size);
      end loop;
   end Set_Random;

   --  The network as a linear program: a row for each node, a variable for
   --  each arc
   procedure Compare_With_LP
     (Net : Network; Answer : Flow_Solution; Name : String)
   is
      Model  : Dense_Problem (Net.Num_Arcs, Net.Num_Nodes);
      Work   : LP.Workspace (Net.Num_Arcs, Net.Num_Nodes);
      Result : LP.Solve_Result (Net.Num_Arcs, Net.Num_Nodes);
   begin
      for A in 1 .. Net.Num_Arcs loop
         Model.Cost (A) := Coeff_Float (Net.Cost (A));
         Model.Upper (A) := Bound_Float (Net.Capacity (A));
         if Net.From (A) /= Net.To (A) then
            Model.A (Net.From (A), A) := 1.0;
            Model.A (Net.To (A), A) := -1.0;
         end if;
      end loop;
      for I in 1 .. Net.Num_Nodes loop
         Model.Row_Min (I) := Bound_Float (Net.Supply (I));
         Model.Row_Max (I) := Bound_Float (Net.Supply (I));
      end loop;
      LP.Solve (Model, Work, Result);
      Check (Result.Status = Answer.Status,
             Name & ": " & Answer.Status'Image & ", but as a linear program "
             & Result.Status'Image);
      if Answer.Status = Optimal_Verified then
         Check (abs (Result.Objective - Long_Float (Answer.Total)) <= 1.0E-2,
                Name & ":" & Answer.Total'Image & ", but as a linear program"
                & Result.Objective'Image);
      end if;
   end Compare_With_LP;

   procedure Test_Networks is
   begin
      for Number in 1 .. 200 loop
         declare
            N        : constant Index := Int (2, 8);
            Net      : Network (N, Int (1, 4 * N));
            Work     : Flow.Flow_Workspace (N, Net.Num_Arcs);
            Answer   : Flow_Solution (N, Net.Num_Arcs);
            Again    : Flow_Solution (N, Net.Num_Arcs);
            Name     : constant String := "network" & Number'Image;
            Verified : Boolean;
         begin
            Set_Random (Net);
            Flow.Solve (Net, Work, Answer);
            Compare_With_LP (Net, Answer, Name);
            Flow.Verify (Net, Answer, Work, Verified);
            Check (Verified, Name & ": not verified again");

            --  Any other flow or total proves nothing. (Other prices can.)
            if Answer.Status = Optimal_Verified then
               Again := Answer;
               for A in 1 .. Net.Num_Arcs loop
                  if Net.From (A) /= Net.To (A) then
                     Again.Flow (A) := Answer.Flow (A) + 1;
                     Flow.Verify (Net, Again, Work, Verified);
                     Check (not Verified, Name & ": accepts another flow");
                     Again.Flow (A) := Answer.Flow (A);
                  end if;
               end loop;
               Again.Total := Answer.Total - 1;
               Flow.Verify (Net, Again, Work, Verified);
               Check (not Verified, Name & ": accepts another total");
            else
               Again := Answer;
               Again.Cut := [others => False];
               Flow.Verify (Net, Again, Work, Verified);
               Check (not Verified, Name & ": infeasible without a reason");
               Again := Answer;
               Again.Status := Optimal_Verified;
               Flow.Verify (Net, Again, Work, Verified);
               Check (not Verified, Name & ": a flow that is none");
            end if;

            --  One path less than needed
            if Answer.Iterations > 0 then
               Flow.Solve (Net, Work, Again, Answer.Iterations - 1);
               Check (Again.Status = Iteration_Limit
                      or else Answer.Status = Infeasible_Verified,
                      Name & ": " & Again.Status'Image & " after a limit");
               Check (Again.Iterations < Answer.Iterations,
                      Name & ": more paths than allowed");
            end if;
         end;
      end loop;
   end Test_Networks;

   procedure Test_Special_Networks is
      Net    : Network (3, 3);
      Work   : Flow.Flow_Workspace (3, 3);
      Answer : Flow_Solution (3, 3);
   begin
      --  A cycle that pays for itself, without any supply
      Net.From := [1, 2, 3];
      Net.To := [2, 3, 1];
      Net.Capacity := [4, 5, 6];
      Net.Cost := [1, 1, -3];
      Flow.Solve (Net, Work, Answer);
      Check (Answer.Status = Optimal_Verified and then Answer.Total = -4
             and then Answer.Flow = [4, 4, 4], "a cycle that pays");

      --  The largest numbers there are; the total does not fit into 64 bits.
      Net.Supply := [Max_Flow, 0, -Max_Flow];
      Net.Capacity := [Max_Flow, Max_Flow, Max_Flow];
      Net.Cost := [Max_Cost, Max_Cost, Max_Cost];
      Flow.Solve (Net, Work, Answer);
      Check (Answer.Status = Invalid_Model, "a total beyond 64 bits");
      Net.Cost := [10 ** 6, 10 ** 6, Max_Cost];
      Flow.Solve (Net, Work, Answer);
      Check (Answer.Status = Optimal_Verified
             and then Answer.Total = 2 * 10 ** 18, "a very large total");

      --  An arc to a node that is not there, and one from there
      declare
         Wrong  : Network (2, 1);
         Memory : Flow.Flow_Workspace (2, 1);
         Result : Flow_Solution (2, 1);
      begin
         Wrong.To := [3];
         Flow.Solve (Wrong, Memory, Result);
         Check (Result.Status = Invalid_Model, "an arc to nowhere");
         Wrong.From := [3];
         Wrong.To := [2];
         Flow.Solve (Wrong, Memory, Result);
         Check (Result.Status = Invalid_Model, "an arc from nowhere");
      end;

      --  Nothing at all
      declare
         Nothing : Network (0, 0);
         Memory  : Flow.Flow_Workspace (0, 0);
         Result  : Flow_Solution (0, 0);
      begin
         Flow.Solve (Nothing, Memory, Result);
         Check (Result.Status = Optimal_Verified and then Result.Total = 0,
                "no nodes");
      end;
   end Test_Special_Networks;

   procedure Test_Transportation is
   begin
      for Number in 1 .. 80 loop
         declare
            S      : constant Index := Int (1, 5);
            D      : constant Index := Int (1, 5);
            Name   : constant String := "transportation" & Number'Image;
            Net    : Network (Flow.Num_Nodes (S, D), Flow.Num_Arcs (S, D));
            Work   : Flow.Flow_Workspace (Net.Num_Nodes, Net.Num_Arcs);
            Answer : Flow_Solution (Net.Num_Nodes, Net.Num_Arcs);
            Cost   : constant Cost_Matrix (1 .. S, 1 .. D) :=
              [for I in 1 .. S =>
                 [for J in 1 .. D => Cost_Between (0, 9)]];
            Supply : constant Flow_Vector (1 .. S) :=
              [for I in 1 .. S => Flow_Value (Int (0, 9))];
            Demand : constant Flow_Vector (1 .. D) :=
              [for J in 1 .. D => Flow_Value (Int (0, 7))];
            Good   : Boolean;
            Here   : Int64;
            Total  : Int64 := 0;
            Goods, Needs : Int64 := 0;
         begin
            for V of Supply loop
               Goods := Goods + V;
            end loop;
            for V of Demand loop
               Needs := Needs + V;
            end loop;
            Flow.Set_Transportation (Cost, Supply, Demand, Net, Good);
            Check (Good, Name & ": too many goods");
            Flow.Solve (Net, Work, Answer);
            Check ((Answer.Status = Optimal_Verified) = (Goods >= Needs)
                   and then (Answer.Status = Infeasible_Verified)
                              = (Goods < Needs),
                   Name & ": " & Answer.Status'Image);
            if Answer.Status = Optimal_Verified then
               for J in 1 .. D loop
                  Here := 0;
                  for I in 1 .. S loop
                     Here := Here + Answer.Flow (Flow.Route (S, D, I, J));
                     Total := Total + Cost (I, J)
                       * Answer.Flow (Flow.Route (S, D, I, J));
                  end loop;
                  Check (Here = Demand (J), Name & ": a demand not met");
               end loop;
               Check (Total = Answer.Total, Name & ": another total");
               Compare_With_LP (Net, Answer, Name);
            end if;
         end;
      end loop;

      declare
         Net  : Network (Flow.Num_Nodes (2, 1), Flow.Num_Arcs (2, 1));
         Good : Boolean;
      begin
         Flow.Set_Transportation
           ([[1], [1]], [Max_Flow, 1], [1], Net, Good);
         Check (not Good, "more goods than Max_Flow");
      end;
   end Test_Transportation;

   procedure Run is
   begin
      Seed (3);
      Test_Assignments;
      Test_Networks;
      Test_Special_Networks;
      Test_Transportation;
      Report ("flow");
   end Run;

end Flow_Tests;
