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

   Paths : Natural := 0;  --  of all random networks
   Stops : Natural := 0;  --  How often a limit ended a part of them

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

   procedure Try_Assignment (Number : Positive) is
   begin
      Seed (Number);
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
         Again  : Assignment (Rows, Cols) :=
           (Rows, Cols, Col_Of | Row_Of => [others => 1],
            Row_Price | Col_Price => [others => 7], Total => 7);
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

         --  What the workspace and the result hold from before does not
         --  matter.
         Flow.Solve_Assignment (Cost, Work, Again);
         Check (Again = Answer, Name & ": another answer the next time");
      end;
   end Try_Assignment;

   --  The largest costs there are
   procedure Test_Large_Costs is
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
   end Test_Large_Costs;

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
         --  More than the nodes need together, or less
         Amount := (if Chance (50) then 1 else -1);
         for V in 1 .. Int (1, Net.Num_Nodes) loop
            Net.Supply (V) := Net.Supply (V) + Amount;
         end loop;
      end if;
      for A in 1 .. Net.Num_Arcs loop
         Net.From (A) := Int (1, Net.Num_Nodes);
         Net.To (A) := Int (1, Net.Num_Nodes);
         Net.Capacity (A) := Flow_Value (Int (0, 12));
         Net.Cost (A) := Cost_Between (Low, Size);
      end loop;
   end Set_Random;

   --  The parts that the status does not mention are zero.
   function Is_Clean (Answer : Flow_Solution) return Boolean is
     ((if Answer.Status /= Optimal_Verified
       then Answer.Total = 0
         and then (for all Amount of Answer.Flow => Amount = 0)
         and then (for all Price of Answer.Potential => Price = 0))
      and then
      (if Answer.Status /= Infeasible_Verified
       then (for all Is_In of Answer.Cut => not Is_In)));

   --  What proves that a flow is optimal, and that there is none
   --  (docs/formulations.md)

   function Are_Right (Net : Network; Answer : Flow_Solution) return Boolean
   is
     (for all A in 1 .. Net.Num_Arcs =>
        (declare
           Way_Up : constant Int64 :=
             Answer.Potential (Net.To (A)) - Answer.Potential (Net.From (A));
         begin
           (if Answer.Flow (A) < Net.Capacity (A) then Way_Up <= Net.Cost (A))
           and then (if Answer.Flow (A) > 0 then Way_Up >= Net.Cost (A))));

   function Is_Cut_Off (Net : Network; Cut : Node_Set) return Boolean is
      Supply, Leaving, Arriving : Int64 := 0;
   begin
      for V in Cut'Range loop
         Supply := Supply + (if Cut (V) then Net.Supply (V) else 0);
      end loop;
      for A in 1 .. Net.Num_Arcs loop
         if Cut (Net.From (A)) /= Cut (Net.To (A)) then
            if Cut (Net.From (A)) then
               Leaving := Leaving + Net.Capacity (A);
            else
               Arriving := Arriving + Net.Capacity (A);
            end if;
         end if;
      end loop;
      return Supply not in -Arriving .. Leaving;
   end Is_Cut_Off;

   --  Other prices and other sets of nodes: some of them prove as much. No
   --  other status proves anything.
   procedure Check_Verdicts
     (Net    : Network;
      Answer : Flow_Solution;
      Work   : in out Flow.Flow_Workspace;
      Name   : String)
   is
      Other    : Flow_Solution := Answer;
      Verified : Boolean;
   begin
      if Answer.Status = Optimal_Verified then
         for V in 1 .. Net.Num_Nodes loop
            Other.Potential (V) := Answer.Potential (V) + Cost_Between (-3, 3);
            Flow.Verify (Net, Other, Work, Verified);
            Check (Verified = Are_Right (Net, Other),
                   Name & ": a wrong verdict on prices");
         end loop;
      end if;
      Other.Status := Infeasible_Verified;
      for Round in 1 .. 4 loop
         for V in 1 .. Net.Num_Nodes loop
            Other.Cut (V) := Chance (50);
         end loop;
         Flow.Verify (Net, Other, Work, Verified);
         Check (Verified = Is_Cut_Off (Net, Other.Cut),
                Name & ": a wrong verdict on a set of nodes");
      end loop;
      Other := Answer;
      for Status in Solve_Status loop
         if Status not in Optimal_Verified | Infeasible_Verified then
            Other.Status := Status;
            Flow.Verify (Net, Other, Work, Verified);
            Check (not Verified, Name & ": verified as " & Status'Image);
         end if;
      end loop;
   end Check_Verdicts;

   --  The network as a linear program: a row for each node, a variable for
   --  each arc. Not where its contracts are checked, which takes long.
   procedure Compare_With_LP
     (Net : Network; Answer : Flow_Solution; Name : String)
   is
      Model  : Dense_Problem (Net.Num_Arcs, Net.Num_Nodes);
      Work   : LP.Workspace (Net.Num_Arcs, Net.Num_Nodes);
      Result : LP.Solve_Result (Net.Num_Arcs, Net.Num_Nodes);
   begin
      if Checks_Contracts then
         return;
      end if;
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

   --  Solved in parts of any size, a network takes the same paths and has the
   --  same answer.
   procedure Check_Parts (Net : Network; Whole : Flow_Solution; Name : String)
   is
      Work  : Flow.Flow_Workspace (Net.Num_Nodes, Net.Num_Arcs);
      Part  : Flow_Solution (Net.Num_Nodes, Net.Num_Arcs);
      Size  : constant Positive := Int (1, 3);
      Limit : Natural := Int (0, Size);
      Sum   : Natural := 0;
   begin
      Check (not Flow.Is_Stopped (Work),
             Name & ": stopped with a new workspace");
      Flow.Continue (Net, Work, Part);
      Check (Part = Whole, Name & ": Continue with a new workspace");
      Part.Flow := [others => 7];
      Flow.Solve (Net, Work, Part, Max_Augmentations => Limit);
      while Flow.Is_Stopped (Work) loop
         Stops := Stops + 1;
         Sum := Sum + Part.Iterations;
         Check (Part.Status = Iteration_Limit and then Part.Iterations = Limit
                and then Is_Clean (Part),
                Name & " in parts: " & Part.Status'Image & " after"
                & Part.Iterations'Image & " of" & Limit'Image & " paths");
         Limit := Int (0, Size);
         Flow.Continue (Net, Work, Part, Max_Augmentations => Limit);
      end loop;
      Part.Iterations := Part.Iterations + Sum;
      Check (Part = Whole,
             Name & " in parts: " & Part.Status'Image & " after"
             & Part.Iterations'Image & " paths, not " & Whole.Status'Image
             & " after" & Whole.Iterations'Image);

      --  Nothing to go on with: as if the network came again
      Flow.Continue (Net, Work, Part);
      Check (Part = Whole, Name & ": Continue after the end");
   end Check_Parts;

   procedure Try_Network (Number : Positive) is
   begin
      Seed (Number);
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
         Paths := Paths + Answer.Iterations;
         Compare_With_LP (Net, Answer, Name);
         Flow.Verify (Net, Answer, Work, Verified);
         Check (Verified, Name & ": not verified again");

         --  What the workspace and the result hold from before does not
         --  matter.
         Again.Status := Unbounded_Verified;
         Again.Flow := [others => 7];
         Again.Total := 7;
         Again.Potential := [others => 7];
         Again.Cut := [others => True];
         Flow.Solve (Net, Work, Again);
         Check (Again = Answer, Name & ": another answer the next time");
         Check (Is_Clean (Again), Name & ": more than its status says");

         --  Any other flow or total proves nothing. (Other prices can.)
         Again := Answer;
         if Answer.Status = Optimal_Verified then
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
            Again.Cut := [others => False];
            Flow.Verify (Net, Again, Work, Verified);
            Check (not Verified, Name & ": infeasible without a reason");
            Again := Answer;
            Again.Status := Optimal_Verified;
            Flow.Verify (Net, Again, Work, Verified);
            Check (not Verified, Name & ": a flow that is none");
         end if;
         Check_Verdicts (Net, Answer, Work, Name);

         --  One path less than needed
         if Answer.Iterations > 0 then
            Flow.Solve (Net, Work, Again, Answer.Iterations - 1);
            Check (Again.Status = Iteration_Limit
                   or else Answer.Status = Infeasible_Verified,
                   Name & ": " & Again.Status'Image & " after a limit");
            Check (Again.Iterations < Answer.Iterations,
                   Name & ": more paths than allowed");
            Check (Is_Clean (Again), Name & ": something left after a limit");
         end if;
         Check_Parts (Net, Answer, Name);
      end;
   end Try_Network;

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
      Check (Answer.Status = Invalid_Model and then Is_Clean (Answer),
             "a total beyond 64 bits");
      Net.Cost := [-Max_Cost, -Max_Cost, -Max_Cost];
      Flow.Solve (Net, Work, Answer);
      Check (Answer.Status = Invalid_Model and then Is_Clean (Answer),
             "a total beyond 64 bits below zero");
      Net.Cost := [10 ** 6, 10 ** 6, Max_Cost];
      Flow.Solve (Net, Work, Answer);
      Check (Answer.Status = Optimal_Verified
             and then Answer.Total = 2 * 10 ** 18, "a very large total");

      --  Arcs in a row whose total reaches its limit, or passes it
      declare
         Row    : Network (6, 5);
         Memory : Flow.Flow_Workspace (6, 5);
         Result : Flow_Solution (6, 5);
      begin
         Row.Supply := [1 => Max_Flow, 6 => -Max_Flow, others => 0];
         Row.From := [1, 2, 3, 4, 5];
         Row.To := [2, 3, 4, 5, 6];
         Row.Capacity := [others => Max_Flow];
         for Unit in Cost_Value range -1 .. 1 loop
            Row.Cost := [5 => 0, others => Unit * 10 ** 6];
            Flow.Solve (Row, Memory, Result);
            Check (Result.Status = Optimal_Verified
                   and then Result.Total = Unit * 4 * 10 ** 18,
                   "the largest total, times" & Unit'Image);
            if Unit /= 0 then
               Row.Cost (5) := Unit;
               Flow.Solve (Row, Memory, Result);
               Check (Result.Status = Invalid_Model and then Is_Clean (Result),
                      "more than the largest total, times" & Unit'Image);
            end if;
         end loop;
      end;

      --  An arc to a node that is not there, and one from there
      declare
         Wrong    : Network (2, 1);
         Memory   : Flow.Flow_Workspace (2, 1);
         Result   : Flow_Solution (2, 1);
         Verified : Boolean;
      begin
         for Is_End in Boolean loop
            Wrong.From := [(if Is_End then 1 else 3)];
            Wrong.To := [(if Is_End then 3 else 2)];
            for Status in Solve_Status loop
               Result.Status := Status;
               Flow.Verify (Wrong, Result, Memory, Verified);
               Check (not Verified,
                      "an arc to or from nowhere, " & Status'Image);
               Flow.Solve (Wrong, Memory, Result);
               Check (Result.Status = Invalid_Model and then Is_Clean (Result),
                      "an arc to or from nowhere");
            end loop;
         end loop;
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

   procedure Try_Transportation (Number : Positive) is
   begin
      Seed (Number);
      declare
         S      : constant Index := Int (1, 5);
         D      : constant Index := Int (1, 5);
         Name   : constant String := "transportation" & Number'Image;
         Net    : Network (Flow.Num_Nodes (S, D), Flow.Num_Arcs (S, D));
         Work   : Flow.Flow_Workspace (Net.Num_Nodes, Net.Num_Arcs);
         Answer : Flow_Solution (Net.Num_Nodes, Net.Num_Arcs);
         Cost   : constant Cost_Matrix (1 .. S, 1 .. D) :=
           [for I in 1 .. S => [for J in 1 .. D => Cost_Between (0, 9)]];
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
         Set_Random (Net);  --  Nothing of this may stay.
         Flow.Set_Transportation (Cost, Supply, Demand, Net, Good);
         Check (Good, Name & ": too many goods");
         Flow.Solve (Net, Work, Answer);
         Check
           (Answer.Status = (if Goods >= Needs then Optimal_Verified
                             else Infeasible_Verified),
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
   end Try_Transportation;

   --  Supplies and demands that reach their limit, or pass it
   procedure Test_Many_Goods is
      Net  : Network (Flow.Num_Nodes (2, 2), Flow.Num_Arcs (2, 2));
      Cost : constant Cost_Matrix := [[1, 2], [3, 4]];
      Good : Boolean;
   begin
      for Supply in Flow_Value range 0 .. 1 loop
         for Demand in Flow_Value range 0 .. 1 loop
            Flow.Set_Transportation
              (Cost, [Max_Flow, Supply], [Demand, Max_Flow], Net, Good);
            Check (Good = (Supply + Demand = 0),
                   "goods beyond Max_Flow:" & Supply'Image & Demand'Image);
         end loop;
      end loop;
      Flow.Set_Transportation
        (Cost, [Max_Flow, Max_Flow], [0, 0], Net, Good);
      Check (not Good, "goods that nobody needs");
      Flow.Set_Transportation
        (Cost, [0, 0], [Max_Flow, Max_Flow], Net, Good);
      Check (not Good, "goods that nobody has");
   end Test_Many_Goods;

   procedure Try (Number : Positive) is
   begin
      Try_Assignment (Number);
      Try_Network (Number);
      Try_Transportation (Number);
   end Try;

   procedure Run is
   begin
      Seed (3);
      Test_Large_Costs;
      Test_Special_Networks;
      Test_Many_Goods;
      if Checks_Contracts then
         for Number in 1 .. 100 loop
            Try (Number);
         end loop;
      else
         for Number in 1 .. 10_000 loop
            Try (Number);
         end loop;
         Check (Paths <= 17_850, "a slower method:" & Paths'Image & " paths");
         Check (Stops >= 17_000, "parts with a limit:" & Stops'Image);
      end if;
      Report ("flow");
   end Run;

end Flow_Tests;
