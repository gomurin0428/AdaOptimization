pragma Ada_2022;

with Optimization.LP;
with Optimization.MIP;
with Optimization.Types;
with Sample_Problems;
with Test_Support;

--  Branch and bound, compared with trying every combination
package body MIP_Tests is
   use Optimization;
   use Optimization.Types;
   use Sample_Problems;
   use Test_Support;

   No_Bound : constant := Infinity_Bound;

   --  The size of the searches of all random problems, and how many of the
   --  hard ones were left without a proved answer
   Nodes, Pivots, Unsolved : Natural := 0;

   --  How often a limit ended a part of a search, and how often there was a
   --  feasible point then
   Stops  : Natural := 0;
   Points : Natural := 0;

   procedure Add_Up (Result : Mixed_Solution) is
   begin
      Nodes := Nodes + Result.Nodes;
      Pivots := Pivots + Result.Iterations;
   end Add_Up;

   --  What Try_All finds: the value is beyond all numbers if the problem is
   --  unbounded.
   type Truth is record
      Status : Solve_Status := Infeasible_Verified;
      Best   : Long_Float := 0.0;
   end record;

   --  All whole numbers within the bounds, each time with a linear program
   --  for the other variables
   function Try_All (Model : Mixed_Problem) return Truth is
      Is_Least : constant Boolean := Model.Linear.Sense = Minimize;
      Right    : Truth;
      Part     : Dense_Problem := Model.Linear;
      Work     : LP.Workspace (Model.Num_Vars, Model.Num_Rows);
      Answer   : LP.Solve_Result (Model.Num_Vars, Model.Num_Rows);

      procedure Try_From (J : Positive) is
      begin
         if J > Model.Num_Vars then
            LP.Solve (Part, Work, Answer);
            if Answer.Status = Unbounded_Verified then
               Right := (Unbounded_Verified,
                         (if Is_Least then Finite_Float'First
                          else Finite_Float'Last));
            elsif Answer.Status = Optimal_Verified
              and then
              (Right.Status = Infeasible_Verified
               or else (if Is_Least then Answer.Objective < Right.Best
                        else Answer.Objective > Right.Best))
            then
               Right := (Optimal_Verified, Answer.Objective);
            end if;
         elsif Model.Is_Integer (J) then
            for Whole in Integer (Long_Float'Ceiling (Model.Linear.Lower (J)))
              .. Integer (Long_Float'Floor (Model.Linear.Upper (J)))
            loop
               Part.Lower (J) := Long_Float (Whole);
               Part.Upper (J) := Long_Float (Whole);
               Try_From (J + 1);
            end loop;
         else
            Try_From (J + 1);
         end if;
      end Try_From;
   begin
      Try_From (1);
      return Right;
   end Try_All;

   --  Whatever has ended the search, the answer is never wrong.
   procedure Check_Answer
     (Name   : String;
      Model  : Mixed_Problem;
      Result : Mixed_Solution;
      Right  : Truth)
   is
      --  By how much First is better than Second
      function Gain (First, Second : Long_Float) return Long_Float is
        (if Model.Linear.Sense = Minimize then Second - First
         else First - Second);

      None : constant Vector (1 .. Result.Num_Vars) := [others => 0.0];
   begin
      Check
        ((case Result.Status is
            when Optimal_Verified                         =>
              Right.Status = Optimal_Verified
              and then Gain (Result.Objective, Right.Best) <= 1.0E-6
              and then Gain (Right.Best, Result.Dual_Bound) <= 1.0E-6,
            when Feasible_Suboptimal                      =>
              Right.Status /= Infeasible_Verified
              and then Gain (Result.Objective, Right.Best) <= 1.0E-6
              and then Gain (Right.Best, Result.Dual_Bound) <= 1.0E-6,
            when Infeasible_Verified | Unbounded_Verified =>
              Result.Status = Right.Status,
            when Iteration_Limit | Numerical_Difficulties => True,
            when others                                   => False),
         Name & ": " & Result.Status'Image & Result.Objective'Image & " and"
         & Result.Dual_Bound'Image & ", not " & Right.Status'Image
         & Right.Best'Image);

      --  What means nothing is zero.
      Check
        ((if Result.Status /= Unbounded_Verified then Result.Ray = None)
         and then
         (if Result.Status not in Optimal_Verified | Feasible_Suboptimal
          then Result.Objective = 0.0 and then Result.Dual_Bound = 0.0)
         and then
         (if Result.Status not in Optimal_Verified | Feasible_Suboptimal
                                | Unbounded_Verified
          then Result.X = None),
         Name & ": something that means nothing is not zero");
   end Check_Answer;

   --  Searched in parts of any size, a problem has the same nodes, the same
   --  pivots and the same answer, to the last bit. Whole is that answer, with
   --  a pool of the same size.
   procedure Check_Parts
     (Name      : String;
      Model     : Mixed_Problem;
      Tolerance : Tolerances;
      Max_Nodes : Index;
      Whole     : Mixed_Solution)
   is
      N       : constant Index := Model.Num_Vars;
      Work    : MIP.Workspace (N, Model.Num_Rows, Max_Nodes);
      Part    : Mixed_Solution (N);
      Best    : Long_Float := Long_Float'Last;
      Size    : constant Positive := Int (1, 5);
      Nodes   : Natural := 0;
      Pivots  : Natural := 0;
      Is_Long : constant Boolean := Chance (50);

      --  The smaller, the better
      function Value return Long_Float is
        (if Model.Linear.Sense = Minimize then Part.Objective
         else -Part.Objective);

      function Most_Nodes return Natural is
        (if Is_Long then 1000 else Int (0, Size));
   begin
      Check (not MIP.Is_Stopped (Work),
             Name & ": stopped with a new workspace");
      MIP.Continue (Model, Work, Part, Tolerance => Tolerance);
      Check (Part = Whole, Name & ": Continue with a new workspace");
      MIP.Solve
        (Model, Work, Part, Most_Nodes, Int (0, 3 * Size), Tolerance);
      while MIP.Is_Stopped (Work) loop
         Stops := Stops + 1;
         Nodes := Nodes + Part.Nodes;
         Pivots := Pivots + Part.Iterations;
         if Part.Status = Feasible_Suboptimal then
            Points := Points + 1;
            Check (MIP.Is_Feasible_Point
                     (Model, Part.X, Part.Objective, Tolerance)
                   and then Value <= Best,
                   Name & " in parts: a worse point," & Value'Image
                   & " after" & Best'Image);
            Best := Value;
         else
            Check (Part.Status = Iteration_Limit
                   and then Best = Long_Float'Last,
                   Name & " in parts: " & Part.Status'Image & " after"
                   & Best'Image);
         end if;
         MIP.Continue
           (Model, Work, Part, Most_Nodes, Int (0, 3 * Size), Tolerance);
      end loop;
      Part.Nodes := Part.Nodes + Nodes;
      Part.Iterations := Part.Iterations + Pivots;
      Check (Part = Whole,
             Name & " in parts: " & Part.Status'Image & " after"
             & Part.Nodes'Image & " nodes and" & Part.Iterations'Image
             & " pivots, not " & Whole.Status'Image & " after"
             & Whole.Nodes'Image & " and" & Whole.Iterations'Image);

      --  Nothing to go on with: as if the problem came again
      MIP.Continue (Model, Work, Part, Tolerance => Tolerance);
      Check (Part = Whole, Name & ": Continue after the end");
   end Check_Parts;

   --  Every way to search gives the right answer, or one that says how much
   --  it knows.
   procedure Check_Searches
     (Name : String; Model : Mixed_Problem; Gap : Tolerance_Value)
   is
      N         : constant Index := Model.Num_Vars;
      M         : constant Dimension := Model.Num_Rows;
      Tolerance : constant Tolerances :=
        (Default_Tolerances with delta Gap => Gap);
      Right : constant Truth := Try_All (Model);

      procedure Try_Limits
        (Max_Nodes      : Index := 40;
         Max_Solves     : Natural := 1000;
         Max_Iterations : Natural := 1000)
      is
         Work   : MIP.Workspace (N, M, Max_Nodes);
         Result : Mixed_Solution (N);
      begin
         MIP.Solve
           (Model, Work, Result, Max_Solves, Max_Iterations, Tolerance);
         Check_Answer
           (Name & ", a pool of" & Max_Nodes'Image & "," & Max_Solves'Image
            & " nodes," & Max_Iterations'Image & " pivots",
            Model, Result, Right);
         Check (Result.Nodes <= Max_Solves, "more nodes than allowed");
         Check (Result.Iterations <= Max_Iterations,
                "more pivots than allowed");
      end Try_Limits;

      Work   : MIP.Workspace (N, M, Max_Nodes => 40);
      Result : Mixed_Solution (N);
      Again  : Mixed_Solution (N);
   begin
      MIP.Solve (Model, Work, Result, Tolerance => Tolerance);
      Check (Result.Status = Right.Status,
             Name & ": " & Result.Status'Image & ", not "
             & Right.Status'Image);
      Check_Answer (Name, Model, Result, Right);
      if Right.Status = Optimal_Verified then
         Check
           (abs (Result.Objective - Right.Best)
              <= 1.0E-6 + Gap * Long_Float'Max (1.0, abs Right.Best),
            Name & ": a value of" & Result.Objective'Image & ", not"
            & Right.Best'Image);
      end if;
      Add_Up (Result);

      --  What the workspace and the result hold from before does not matter.
      Again.Status := Nonconvex_Objective;
      Again.Nodes := 7;
      Again.Iterations := 7;
      Again.Objective := 7.0;
      Again.Dual_Bound := 7.0;
      Again.X := [others => 7.0];
      Again.Ray := [others => 7.0];
      MIP.Solve (Model, Work, Again, Tolerance => Tolerance);
      Check (Again = Result, Name & ": another answer the next time");
      Check_Parts (Name, Model, Tolerance, Max_Nodes => 40, Whole => Result);

      if Checks_Contracts then
         Try_Limits (Max_Nodes => Int (1, 4));
         Try_Limits (Max_Solves => Int (0, 3));
         Try_Limits (Max_Iterations => Int (0, 3));
      else
         for Limit in 0 .. 3 loop
            Try_Limits (Max_Nodes => Limit + 1);
            Try_Limits (Max_Solves => Limit);
            Try_Limits (Max_Iterations => Limit);
         end loop;
      end if;
   end Check_Searches;

   --  Small bounds, which may be fractions, and often not only integers; the
   --  other variables may lack a bound.
   procedure Try_Any (Number : Positive) is
   begin
      Seed (Number);
      declare
         N       : constant Index := Int (1, 4);
         M       : constant Dimension := Int (0, 3);
         Wholes  : constant Natural := (if Chance (50) then 100 else 60);
         Quarter : constant Natural := (if Chance (50) then 0 else 3);
         Unit    : constant Coeff_Float := (if Chance (50) then 1.0 else 0.7);
         Model   : Mixed_Problem (N, M);
      begin
         Set_Random (Model.Linear);
         for J in 1 .. N loop
            Model.Is_Integer (J) := Chance (Wholes);
            Model.Linear.Cost (J) := Model.Linear.Cost (J) * Unit;
            Model.Linear.Lower (J) :=
              Long_Float (Int (-2, 0)) - 0.25 * Long_Float (Int (0, Quarter));
            Model.Linear.Upper (J) := Model.Linear.Lower (J)
              + Long_Float (Int (0, 3)) + 0.25 * Long_Float (Int (0, Quarter));
            if not Model.Is_Integer (J) then
               if Chance (30) then
                  Model.Linear.Lower (J) := -No_Bound;
               end if;
               if Chance (30) then
                  Model.Linear.Upper (J) := No_Bound;
               end if;
            end if;
         end loop;
         Check_Searches ("MIP" & Number'Image, Model, Gap => 1.0E-7);
      end;
   end Try_Any;

   --  A row that whole numbers hardly ever fill. The last variable is always
   --  1: with a wide gap, what it costs makes the values large, and thereby
   --  the difference of two points small.
   procedure Try_Row (Number : Positive) is
      N       : constant := 4;
      Is_Wide : Boolean;
      Model   : Mixed_Problem (N, 1);
   begin
      Seed (Number);
      Is_Wide := Chance (50);
      Model.Is_Integer := [others => True];
      Model.Linear.Sense := (if Chance (50) then Minimize else Maximize);
      Model.Linear.Lower (N) := 1.0;
      Model.Linear.Upper (N) := 1.0;
      Model.Linear.Cost (N) := (if Is_Wide then 1000.0 else 0.0);
      for J in 1 .. N - 1 loop
         Model.Linear.Cost (J) := Long_Float (Int (5, 20))
           * (if Model.Linear.Sense = Minimize then -1.0 else 1.0);
         Model.Linear.Upper (J) := Long_Float (Int (1, 3));
         Model.Linear.A (1, J) := Long_Float (Int (3, 15));
      end loop;
      Model.Linear.Row_Max := [Long_Float (Int (15, 40))];
      Check_Searches ("a row that is hard to fill" & Number'Image, Model,
                      Gap => (if Is_Wide then 1.0E-2 else 1.0E-7));
   end Try_Row;

   --  Variables without a whole value, and rows, with far bounds
   procedure Try_Far (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (2, 5);
         M      : constant Index := Int (1, 3);
         Name   : constant String := "MIP" & Number'Image & ", far bounds";
         Model  : Mixed_Problem (N, M);
         Work   : MIP.Workspace (N, M, Max_Nodes => 20);
         Result : Mixed_Solution (N);
         Right  : Truth;
      begin
         Set_Random (Model.Linear);
         Turn_Around (Model.Linear);
         for J in 1 .. N loop
            Model.Is_Integer (J) := Chance (50);
            if Model.Is_Integer (J) then
               Model.Linear.Lower (J) := Long_Float (Int (-2, 0));
               Model.Linear.Upper (J) := Long_Float (Int (0, 2));
            end if;
         end loop;
         Right := Try_All (Model);
         if Right.Status /= Unbounded_Verified
           and then not Runs_Away (Model.Linear, Is_Empty => True)
         then
            Set_Far_Bounds (Model.Linear);
            MIP.Solve (Model, Work, Result);
            Check (Result.Status = Right.Status,
                   Name & ": " & Result.Status'Image & ", not "
                   & Right.Status'Image);
            Check_Answer (Name, Model, Result, Right);
            Add_Up (Result);
         end if;
      end;
   end Try_Far;

   --  A row of whole numbers that are so large that the tolerance for the
   --  size of its bound is more than one. It must hold exactly, and there is
   --  often a sum that misses the bound by one.
   procedure Try_Heavy (Number : Positive) is
      type Whole is range -2 ** 62 .. 2 ** 62;
      type Whole_Vector is array (Positive range <>) of Whole;
   begin
      Seed (Number);
      declare
         N           : constant Index := Int (2, 5);
         Unit        : constant Whole := 10 ** Int (5, 8);
         Is_Equation : constant Boolean := Chance (50);
         Name        : constant String := "a heavy row" & Number'Image;
         Weight      : Whole_Vector (1 .. N);
         Copies      : Whole_Vector (1 .. N);
         Worth       : Whole_Vector (1 .. N);
         Limit       : Whole := Whole (Int (-1, 1));
         Best        : Whole := -1;
         Model       : Mixed_Problem (N, 1);
         Work        : MIP.Workspace (N, 1, Max_Nodes => 11);
         Result      : Mixed_Solution (N);

         function Fits (Load : Whole) return Boolean is
           (if Is_Equation then Load = Limit else Load <= Limit);

         procedure Try_From (J : Positive; Load, Value : Whole) is
         begin
            if J > N then
               if Fits (Load) then
                  Best := Whole'Max (Best, Value);
               end if;
            else
               for K in 0 .. Copies (J) loop
                  Try_From (J + 1, Load + K * Weight (J),
                            Value + K * Worth (J));
               end loop;
            end if;
         end Try_From;

         Load : Whole := 0;
      begin
         for J in 1 .. N loop
            Weight (J) := Unit * Whole (Int (1, 9)) + Whole (Int (-2, 2));
            Copies (J) := Whole (Int (1, 2));
            Worth (J) := Whole (Int (1, 9));
            Limit := Limit
              + Weight (J) * Whole (Int (0, Integer (Copies (J))));
            Model.Is_Integer (J) := True;
            Model.Linear.Cost (J) := Long_Float (Worth (J));
            Model.Linear.Upper (J) := Long_Float (Copies (J));
            Model.Linear.A (1, J) := Long_Float (Weight (J));
         end loop;
         Try_From (1, Load => 0, Value => 0);
         Model.Linear.Sense := Maximize;
         Model.Linear.Row_Max := [Long_Float (Limit)];
         if Is_Equation then
            Model.Linear.Row_Min := Model.Linear.Row_Max;
         end if;
         MIP.Solve (Model, Work, Result);
         Check
           ((if Best >= 0
             then Result.Status = Optimal_Verified
               and then abs (Result.Objective - Long_Float (Best)) <= 1.0E-6
             else Result.Status = Infeasible_Verified),
            Name & ": " & Result.Status'Image & Result.Objective'Image
            & ", not" & Best'Image);
         if Result.Status = Optimal_Verified then
            for J in 1 .. N loop
               Load := Load + Weight (J) * Whole (Result.X (J));
            end loop;
            Check (Fits (Load),
                   Name & ":" & Load'Image & ", not" & Limit'Image);
         end if;
         Add_Up (Result);
      end;
   end Try_Heavy;

   procedure Test_Fractions is
      Model  : Mixed_Problem (2, 0);
      Work   : MIP.Workspace (2, 0, Max_Nodes => 4);
      Result : Mixed_Solution (2);
   begin
      Model.Is_Integer := [False, True];
      Model.Linear.Lower (2) := 0.25;
      Model.Linear.Upper (2) := 0.75;
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Infeasible_Verified and then Result.Nodes = 0,
             "no whole number between the bounds: " & Result.Status'Image);
   end Test_Fractions;

   --  Small mixed problems with answers that are easy to see
   procedure Test_Mixed is
      Model  : Mixed_Problem (2, 1);
      Work   : MIP.Workspace (2, 1, Max_Nodes => 4);
      Result : Mixed_Solution (2);
   begin
      --  Maximize 3 X (1) + X (2), 2 X (1) + X (2) <= 7.5, X (1) whole
      Model.Is_Integer := [True, False];
      Model.Linear.Sense := Maximize;
      Model.Linear.Cost := [3.0, 1.0];
      Model.Linear.A := [[2.0, 1.0]];
      Model.Linear.Row_Max := [7.5];
      Model.Linear.Upper := [10.0, No_Bound];
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Optimal_Verified
             and then Result.X (1) = 3.0
             and then abs (Result.X (2) - 1.5) <= 1.0E-9
             and then abs (Result.Objective - 10.5) <= 1.0E-9,
             "one integer of two variables");

      --  The other variable has no end.
      Model.Linear.A := [[2.0, -1.0]];
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Unbounded_Verified
             and then Result.Objective = 0.0
             and then Result.Dual_Bound = 0.0,
             "an unbounded MIP: " & Result.Status'Image);

      --  Nothing of the last answer is left.
      Model.Linear.Upper (1) := No_Bound;
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Invalid_Model, "an integer without a bound");
      Check (Result.Ray = [0.0, 0.0], "an old ray");

      --  No end, but no point either: 2 X (1) = 1, with the largest bounds
      Model.Linear.Lower (1) := -Max_Integer;
      Model.Linear.Upper (1) := Max_Integer;
      Model.Linear.A := [[2.0, 0.0]];
      Model.Linear.Row_Min := [1.0];
      Model.Linear.Row_Max := [1.0];
      MIP.Solve (Model, Work, Result);
      Check_Answer
        ("no end and no point", Model, Result, (Infeasible_Verified, 0.0));
      Check (Result.Status = Infeasible_Verified, "no end and no point: "
             & Result.Status'Image);

      --  Minimize X (1) + X (2), 2 X (1) + X (2) >= 2.5: the value need not
      --  be a whole number, although the costs are.
      Model.Linear.Sense := Minimize;
      Model.Linear.Cost := [1.0, 1.0];
      Model.Linear.A := [[2.0, 1.0]];
      Model.Linear.Row_Min := [2.5];
      Model.Linear.Row_Max := [No_Bound];
      Model.Linear.Lower := [0.0, 0.0];
      Model.Linear.Upper := [3.0, 3.0];
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Optimal_Verified
             and then abs (Result.Objective - 1.5) <= 1.0E-9,
             "half of a whole number:" & Result.Objective'Image);

      --  The largest bounds of an integer, and those beyond
      Model.Linear.Lower (1) := -Max_Integer;
      Model.Linear.Upper (1) := Max_Integer;
      Check (Is_Valid (Model), "the largest bounds of an integer");
      Model.Linear.Upper (1) := Max_Integer + 1.0;
      Check (not Is_Valid (Model), "an integer that is too large");
      Model.Linear.Lower (1) := -Max_Integer - 1.0;
      Check (not Is_Valid (Model), "an integer that is too large and small");
      Model.Linear.Upper (1) := Max_Integer;
      Check (not Is_Valid (Model), "an integer that is too small");
      Model.Linear.Lower (1) := 0.0;
      Model.Linear.Upper (2) := -1.0;
      Check (not Is_Valid (Model), "a linear program that is wrong");
   end Test_Mixed;

   --  Parts of the tree that have no end, or whose numbers are large: they
   --  must not hide the other parts.
   procedure Test_Sizes is
      Model  : Mixed_Problem (4, 2);
      Work   : MIP.Workspace (4, 2, Max_Nodes => 10);
      Result : Mixed_Solution (4);
      Far    : Mixed_Problem (3, 2);
      Room   : MIP.Workspace (3, 2, Max_Nodes => 10);
      Answer : Mixed_Solution (3);
      Whole  : Mixed_Problem (1, 0);
   begin
      --  The first row makes the whole numbers zero. Then the objective is
      --  -5.0E-8 X (4), and nothing stops X (4).
      Model.Is_Integer := [True, True, True, False];
      Model.Linear.Cost := [0.0, -90.0, -50.0, -5.0E-8];
      Model.Linear.Upper := [1.0, 1.0, 1.0, No_Bound];
      Model.Linear.A := [[-3.0, 2.0, 2.0, 0.0], [-1.0, -1.0, 3.0, -1.0]];
      Model.Linear.Row_Min := [0.0, -No_Bound];
      Model.Linear.Row_Max := [0.0, 1.0];
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Unbounded_Verified,
             "a small cost without end: " & Result.Status'Image);
      Model.Linear.Upper (4) := 1.0E6;
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Optimal_Verified
             and then abs (Result.Objective + 0.05) <= 1.0E-9,
             "a small cost: " & Result.Status'Image
             & Result.Objective'Image);

      --  The best point is (0, 0, 9.0E9).
      Far.Is_Integer := [True, True, False];
      Far.Linear.Cost := [3000.0, 4.0E9, 0.0];
      Far.Linear.Upper := [1.0, 1.0, No_Bound];
      Far.Linear.A := [[0.0, 800.0, 9.0], [0.0, 8.0E7, 0.0]];
      Far.Linear.Row_Min := [8.1E10, 0.0];
      Far.Linear.Row_Max := [No_Bound, 0.0];
      MIP.Solve (Far, Room, Answer);
      Check (Answer.Status = Optimal_Verified
             and then abs Answer.Objective <= 1.0E-6,
             "large numbers: " & Answer.Status'Image
             & Answer.Objective'Image);

      --  The primal tolerance of 2.0E7 is 2: no whole number is beyond its
      --  bound for that.
      Whole.Is_Integer := [True];
      Whole.Linear.Upper := [2.0E7];
      Check (Has_Whole_Numbers (Whole, [2.0E7])
             and then not Has_Whole_Numbers (Whole, [20_000_001.0])
             and then not Has_Whole_Numbers (Whole, [-1.0])
             and then not Has_Whole_Numbers (Whole, [0.5]),
             "a whole number beyond its bound");
   end Test_Sizes;

   --  With too few pivots for a linear program, nothing is known about its
   --  part of the tree.
   procedure Test_Few_Pivots is
      Model  : Mixed_Problem (3, 2);
      Work   : MIP.Workspace (3, 2, Max_Nodes => 10);
      Result : Mixed_Solution (3);
   begin
      --  The example of the README with whole numbers
      Model.Is_Integer := [others => True];
      Model.Linear.Cost := [-3.0, -2.0, -4.0];
      Model.Linear.Upper := [others => 10.0];
      Model.Linear.A := [[1.0, 1.0, 2.0], [2.0, 0.0, 3.0]];
      Model.Linear.Row_Max := [8.0, 12.0];
      for Limit in 0 .. 1 loop
         MIP.Solve (Model, Work, Result, Max_Iterations => Limit);
         Check (Result.Status = Iteration_Limit,
                "at most" & Limit'Image & " pivots: " & Result.Status'Image);
      end loop;
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Optimal_Verified
             and then abs (Result.Objective + 22.0) <= 1.0E-9,
             "enough pivots: " & Result.Status'Image);
   end Test_Few_Pivots;

   --  A search goes on only with the problem and the tolerances that it began
   --  with. With any others, it starts again. Solve always does.
   procedure Test_Other_Problem is
      Work   : MIP.Workspace (3, 2, Max_Nodes => 10);
      Used   : MIP.Workspace (3, 2, Max_Nodes => 10);
      Fresh  : MIP.Workspace (3, 2, Max_Nodes => 10);
      Result : Mixed_Solution (3);
      Again  : Mixed_Solution (3);
      First  : Mixed_Solution (3);
      Right  : Mixed_Solution (3);
   begin
      for Change in 0 .. 9 loop
         for Limit in 1 .. 3 loop
            declare
               Model     : Mixed_Problem (3, 2);
               Linear    : Dense_Problem renames Model.Linear;
               Tolerance : Tolerances := Default_Tolerances;
            begin
               Model.Is_Integer := [others => True];
               Linear.Cost := [-3.0, -2.0, -4.0];
               Linear.Upper := [others => 10.0];
               Linear.A := [[1.0, 1.0, 2.0], [2.0, 0.0, 3.0]];
               Linear.Row_Max := [8.5, 11.5];
               MIP.Solve (Model, Fresh, First);
               MIP.Solve (Model, Used, Result, Max_Iterations => Limit);
               MIP.Solve (Model, Work, Result, Max_Iterations => Limit);
               Check (MIP.Is_Stopped (Work)
                      and then Result.Iterations <= Limit
                      and then First.Iterations > Limit,
                      "nothing is left after" & Limit'Image & " pivots of"
                      & First.Iterations'Image);
               case Change is
                  when 0      => null;
                  when 1      => Linear.Cost (1) := -1.0;
                  when 2      => Linear.Lower (3) := 1.0;
                  when 3      => Linear.Upper (1) := 2.0;
                  when 4      => Linear.A (2, 1) := 4.0;
                  when 5      => Linear.Row_Min (2) := 11.0;
                  when 6      => Linear.Row_Max (1) := 7.5;
                  when 7      => Linear.Sense := Maximize;
                  when 8      => Model.Is_Integer (1) := False;
                  when others => Tolerance.Gap := 1.0E-6;
               end case;
               MIP.Solve (Model, Fresh, Right, Tolerance => Tolerance);
               MIP.Solve (Model, Used, Again, Tolerance => Tolerance);
               Check (Again = Right,
                      "Solve after a search that stopped, change"
                      & Change'Image & ": " & Again.Status'Image
                      & Again.Objective'Image & ", not"
                      & Right.Objective'Image);
               MIP.Continue (Model, Work, Result, Tolerance => Tolerance);
               if Change = 0 then
                  Check (Result.Status = Optimal_Verified
                         and then Result.Objective = First.Objective
                         and then Result.Iterations = First.Iterations - Limit,
                         "the rest of a search:" & Result.Iterations'Image
                         & " pivots after" & Limit'Image & ", not"
                         & First.Iterations'Image);
               else
                  Check ((if Change < 9 then Right /= First),
                         "the change" & Change'Image & " does not matter");
                  Check (Result = Right,
                         "a search goes on with another problem,"
                         & Change'Image & ": " & Result.Status'Image
                         & Result.Objective'Image & ", not"
                         & Right.Objective'Image);
               end if;
               MIP.Solve (Model, Used, Again, Max_Iterations => 0);
               Linear.Lower (2) := 11.0;
               MIP.Solve (Model, Used, Again);
               Check (Again.Status = Invalid_Model
                      and then not MIP.Is_Stopped (Used),
                      "a search goes on with a problem that is none");
            end;
         end loop;
      end loop;
   end Test_Other_Problem;

   --  A linear program that the simplex method fails at leaves its part of
   --  the tree open.
   procedure Test_Difficulties is
      Large  : constant := 8.0E9;
      Model  : Mixed_Problem (3, 3);
      Work   : MIP.Workspace (3, 3, Max_Nodes => 4);
      Result : Mixed_Solution (3);
   begin
      --  The only point is (0, 8.0E9), with 0 or 1 for the third variable.
      Model.Is_Integer := [False, False, True];
      Model.Linear.Cost := [1.0, 1.0, 0.0];
      Model.Linear.Lower := [-No_Bound, -No_Bound, 0.0];
      Model.Linear.Upper := [No_Bound, No_Bound, 1.0];
      Model.Linear.A := [[-60.0, 0.0, 0.0], [0.0, -3.0, 0.0],
                         [90.0, 60.0, 0.0]];
      Model.Linear.Row_Min := [0.0, -No_Bound, 60.0 * Large];
      Model.Linear.Row_Max := [No_Bound, -3.0 * Large, 60.0 * Large];
      MIP.Solve (Model, Work, Result);
      Check
        (Result.Status = Numerical_Difficulties
         or else
         (Result.Status = Optimal_Verified
          and then abs (Result.Objective / Large - 1.0) <= 1.0E-6),
         "a single point far away: " & Result.Status'Image);
   end Test_Difficulties;

   --  The objective is zero wherever X1 = X2. But the rounding error of a
   --  reduced cost, times bounds as far away as these, is more than the gap
   --  may be: no linear program of the search has an answer. The status says
   --  that a limit was the reason only if the pool was too small once.
   procedure Test_Undecided is
      Model  : Mixed_Problem (5, 1);
      Result : Mixed_Solution (5);
   begin
      Model.Is_Integer := [1 | 2 => False, others => True];
      Model.Linear.Cost := [0.1, -0.1, others => 0.0];
      Model.Linear.Lower := [1 | 2 => -1.0E12, others => 0.0];
      Model.Linear.Upper := [1 | 2 => 1.0E12, others => 1.0];
      Model.Linear.A := [[0.3, -0.3, others => 0.0]];
      Model.Linear.Row_Min := [0.0];
      Model.Linear.Row_Max := [0.0];
      for Max_Nodes in 3 .. 5 loop
         declare
            Work : MIP.Workspace (5, 1, Max_Nodes);
         begin
            MIP.Solve (Model, Work, Result);
            Check
              (Result.Status = (if Max_Nodes = 3 then Iteration_Limit
                                else Numerical_Difficulties),
               "bounds of 1.0E12, a pool of" & Max_Nodes'Image & ": "
               & Result.Status'Image);
         end;
      end loop;
   end Test_Undecided;

   --  The terms of the objective are large and cancel out. In a wide range of
   --  x, their rounding errors are larger than the gap may be: no linear
   --  program is solved until the search has halved the range often enough.
   procedure Test_Halves is
      Model  : Mixed_Problem (2, 1);
      Work   : MIP.Workspace (2, 1, Max_Nodes => 10);
      Result : Mixed_Solution (2);
   begin
      Model.Is_Integer := [True, False];
      Model.Linear.Cost := [-6.0E7, 6.0E7];
      Model.Linear.Lower := [0.0, 1.0];
      Model.Linear.Upper := [4.0, 1.0];
      Model.Linear.A := [[600.0, 0.0]];
      Model.Linear.Row_Max := [600.0];
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Optimal_Verified
             and then Result.X = [1.0, 1.0] and then Result.Nodes <= 7,
             "a range that has to be halved: " & Result.Status'Image
             & Result.Nodes'Image & " nodes");
   end Test_Halves;

   --  The search as it is meant to go
   procedure Test_Search is
      One    : Mixed_Problem (1, 1);
      Small  : Mixed_Solution (1);
      Two    : Mixed_Problem (2, 3);
      Room   : MIP.Workspace (2, 3, Max_Nodes => 4);
      Pair   : Mixed_Solution (2);
      Plain  : LP.Solve_Result (2, 3);
      Bare   : LP.Workspace (2, 3);
   begin
      --  Maximize 1.5 X, 2 X <= 5: the parts are 0 .. 2 and 3 .. 9. The
      --  second one is closed without a linear program, since 2 * 3 > 5.
      One.Is_Integer := [True];
      One.Linear.Sense := Maximize;
      One.Linear.Cost := [1.5];
      One.Linear.Upper := [9.0];
      One.Linear.A := [[2.0]];
      One.Linear.Row_Max := [5.0];
      for Max_Nodes in 1 .. 2 loop
         declare
            Work : MIP.Workspace (1, 1, Max_Nodes);
         begin
            MIP.Solve (One, Work, Small);
            Check
              (Small.X = [2.0] and then Small.Objective = 3.0
               and then
               (if Max_Nodes = 1
                then Small.Status = Feasible_Suboptimal
                  and then Small.Nodes = 1
                  and then abs (Small.Dual_Bound - 3.75) <= 1.0E-9
                else Small.Status = Optimal_Verified
                  and then Small.Nodes = 2),
               "a pool of" & Max_Nodes'Image & ": " & Small.Status'Image
               & Small.Dual_Bound'Image & " after" & Small.Nodes'Image);
         end;
      end loop;

      --  3 X (1) + 5 X (2) = 16 only for (2, 2), which rounding the first
      --  point does not find. Without room for the two parts, the search ends
      --  there as it does at the other limits.
      Two.Is_Integer := [True, True];
      Two.Linear.Cost := [1.0, 1.0];
      Two.Linear.Upper := [9.0, 9.0];
      Two.Linear.A := [[3.0, 5.0], others => [0.0, 0.0]];
      Two.Linear.Row_Min (1) := 16.0;
      Two.Linear.Row_Max (1) := 16.0;
      for Is_Large in Boolean loop
         declare
            Work : MIP.Workspace
              (2, 3, Max_Nodes => (if Is_Large then 19 else 1));
         begin
            MIP.Solve (Two, Work, Pair);
            Check ((if Is_Large
                    then Pair.Status = Optimal_Verified
                      and then Pair.X = [2.0, 2.0]
                    else Pair.Status = Iteration_Limit
                      and then Pair.Nodes = 1),
                   "a large pool, " & Is_Large'Image & ": "
                   & Pair.Status'Image & Pair.Nodes'Image & " nodes");
         end;
      end loop;

      --  1.25 <= X <= 1.75 has no whole number, but where only one side is
      --  bounded, the first linear program is enough for a point.
      One.Linear.Sense := Minimize;
      One.Linear.Cost := [0.7];
      for Is_Negative in Boolean loop
         for Is_Lower in Boolean loop
            One.Linear.A := [[(if Is_Negative then -1.0 else 1.0)]];
            One.Linear.Cost (1) := (if Is_Lower then 0.7 else -0.7);
            One.Linear.Row_Min := [-No_Bound];
            One.Linear.Row_Max := [No_Bound];
            if Is_Lower = Is_Negative then
               One.Linear.Row_Max (1) := (if Is_Negative then -1.25 else 1.75);
            else
               One.Linear.Row_Min (1) := (if Is_Negative then -1.75 else 1.25);
            end if;
            declare
               Work : MIP.Workspace (1, 1, Max_Nodes => 4);
            begin
               MIP.Solve (One, Work, Small, Max_Solves => 1);
               Check
                 (Small.Status = Feasible_Suboptimal
                  and then Small.X (1) = (if Is_Lower then 2.0 else 1.0),
                  "the first node" & Is_Negative'Image & Is_Lower'Image
                  & ": " & Small.Status'Image & Small.X (1)'Image);
            end;
         end loop;
      end loop;

      --  0.3 X (1) >= 2.1 gives 7.000000000000001, which means 7, while
      --  X (2) >= 1.25 has to go up to 2. The last row says nothing.
      Two.Linear.Cost := [0.7, 0.7];
      Two.Linear.Upper := [20.0, 20.0];
      Two.Linear.A := [[0.3, 0.0], [0.0, 1.0], [0.0, 0.0]];
      Two.Linear.Row_Min := [2.1, 1.25, -1.0];
      Two.Linear.Row_Max := [No_Bound, No_Bound, 1.0];
      MIP.Solve (Two, Room, Pair, Max_Solves => 1);
      Check (Pair.Status = Feasible_Suboptimal and then Pair.X = [7.0, 2.0],
             "a rounding error and a fraction:" & Pair.X (1)'Image
             & Pair.X (2)'Image);

      --  X (1) = 2 X (2) and X (1) >= 1.6: 1.6 and 0.8 are near 2 and 1.
      Two.Linear.A := [[1.0, -2.0], [1.0, 0.0], [0.0, 0.0]];
      Two.Linear.Row_Min := [0.0, 1.6, -1.0];
      Two.Linear.Row_Max := [0.0, No_Bound, 1.0];
      MIP.Solve (Two, Room, Pair, Max_Solves => 1);
      Check (Pair.Status = Feasible_Suboptimal and then Pair.X = [2.0, 1.0],
             "the nearest whole numbers:" & Pair.X (1)'Image
             & Pair.X (2)'Image);

      --  Without whole numbers, it is the linear program.
      Two.Is_Integer := [False, False];
      MIP.Solve (Two, Room, Pair);
      LP.Solve (Two.Linear, Bare, Plain);
      Check (Pair.Status = Optimal_Verified and then Pair.Nodes = 1
             and then Pair.X = Plain.X and then Plain.Iterations > 0
             and then Pair.Iterations = Plain.Iterations,
             "a linear program:" & Pair.Iterations'Image & " pivots, not"
             & Plain.Iterations'Image);

      --  Maximize 1.5 X (1) + 1000 X (2) with 2 X (1) <= 5 and X (2) = 1:
      --  1003.75 at first, and 1003 is near enough for one percent.
      Two.Is_Integer := [True, True];
      Two.Linear := (2, 3, Maximize, Cost => [1.5, 1000.0],
                     Lower => [0.0, 1.0], Upper => [9.0, 1.0],
                     A => [[2.0, 0.0], others => [0.0, 0.0]],
                     Row_Min => [others => -No_Bound],
                     Row_Max => [5.0, others => No_Bound]);
      MIP.Solve
        (Two, Room, Pair,
         Tolerance => (Default_Tolerances with delta Gap => 1.0E-2));
      Check (Pair.Status = Optimal_Verified and then Pair.Nodes = 1
             and then Pair.X = [2.0, 1.0]
             and then abs (Pair.Dual_Bound - 1003.75) <= 1.0E-9,
             "near enough:" & Pair.Nodes'Image & " nodes,"
             & Pair.Dual_Bound'Image);
   end Test_Search;

   --  Numbers of very different sizes: a linear program that is known to have
   --  whole numbers at its best point
   procedure Try_Hard (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 6);
         M      : constant Dimension := Int (0, 5);
         Model  : Mixed_Problem (N, M);
         Answer : Solution (N, M);
         Work   : MIP.Workspace (N, M, Max_Nodes => 40);
         Result : Mixed_Solution (N);
      begin
         Set_Hard (Model.Linear, Answer);
         for J in 1 .. N loop
            Model.Is_Integer (J) := Chance (60);
            if Model.Is_Integer (J) then
               Model.Linear.Lower (J) := Long_Float'Max
                 (Model.Linear.Lower (J),
                  Answer.X (J) - Long_Float (Int (0, 3)));
               Model.Linear.Upper (J) := Long_Float'Min
                 (Model.Linear.Upper (J),
                  Answer.X (J) + Long_Float (Int (0, 3)));
            end if;
         end loop;
         MIP.Solve (Model, Work, Result, Max_Solves => 1000);
         if Result.Status in Feasible_Suboptimal | Iteration_Limit
           | Numerical_Difficulties
         then
            Unsolved := Unsolved + 1;
         else
            Check
              (Result.Status = Optimal_Verified
               and then
               abs (Result.Objective - Answer.Objective)
                 <= 2.0E-7 * Long_Float'Max (1.0, abs Answer.Objective),
               "hard MIP" & Number'Image & ": " & Result.Status'Image
               & Result.Objective'Image & ", not" & Answer.Objective'Image);
         end if;
         Add_Up (Result);
         if Result.Nodes < 1000 then
            Check_Parts
              ("hard MIP" & Number'Image, Model, Default_Tolerances,
               Max_Nodes => 40, Whole => Result);
         end if;
      end;
   end Try_Hard;

   procedure Try_Knapsack (Number : Positive) is
   begin
      Seed (Number);
      declare
         N             : constant Index := Int (1, 7);
         Capacity      : constant Positive := Int (10, 40);
         Value, Weight : Coeff_Vector (1 .. N);
         Copies        : Match_Vector (1 .. N);
         Model         : Mixed_Problem (N, 1);
         Work          : MIP.Workspace (N, 1, Max_Nodes => 60);
         Result        : Mixed_Solution (N);
         Weight_Of     : Positive;

         --  By dynamic programming: the best value for each capacity
         Best          : array (0 .. Capacity) of Long_Float :=
           [others => 0.0];
      begin
         for J in 1 .. N loop
            Value (J) := Coeff_Float (Int (1, 30));
            Weight_Of := Int (1, 15);
            Weight (J) := Coeff_Float (Weight_Of);
            Copies (J) := Int (0, 3);
            for K in 1 .. Copies (J) loop
               for C in reverse Weight_Of .. Capacity loop
                  Best (C) := Long_Float'Max
                    (Best (C), Best (C - Weight_Of) + Value (J));
               end loop;
            end loop;
         end loop;
         Set_Random (Model.Linear);  --  Nothing of this may stay.
         MIP.Set_Knapsack
           (Value, Weight, Copies, Coeff_Float (Capacity), Model);
         MIP.Solve (Model, Work, Result);
         Check (Result.Status = Optimal_Verified
                and then abs (Result.Objective - Best (Capacity)) <= 1.0E-6,
                "knapsack" & Number'Image & ": " & Result.Status'Image
                & Result.Objective'Image & ", not" & Best (Capacity)'Image);
         Add_Up (Result);
      end;
   end Try_Knapsack;

   procedure Try_Lots (Number : Positive; Lots, Lines : Index) is
      Name       : constant String := "lots" & Number'Image;
      Cost, Load : Matrix (1 .. Lots, 1 .. Lines);
      Capacity   : Coeff_Vector (1 .. Lines);
      Model      : Mixed_Problem (Lots * Lines, Lots + Lines);
      Work       : MIP.Workspace (Lots * Lines, Lots + Lines, 40);
      Result     : Mixed_Solution (Lots * Lines);
      Best       : Long_Float := 1.0E9;

      --  The least cost of the lots from Lot on
      procedure Go_On (Lot : Positive; Left : Coeff_Vector; Sum : Long_Float)
      is
         Rest : Coeff_Vector := Left;
      begin
         if Lot > Lots then
            Best := Long_Float'Min (Best, Sum);
            return;
         end if;
         for Line in 1 .. Lines loop
            if Load (Lot, Line) <= Left (Line) then
               Rest (Line) := Left (Line) - Load (Lot, Line);
               Go_On (Lot + 1, Rest, Sum + Cost (Lot, Line));
               Rest (Line) := Left (Line);
            end if;
         end loop;
      end Go_On;

      --  The answer as a table of lots and lines
      procedure Check_Lots is
         Used : Vector (1 .. Lines) := [others => 0.0];
         Sum  : Long_Float := 0.0;
         Here : Long_Float;
      begin
         for Lot in 1 .. Lots loop
            Check ((for some Line in 1 .. Lines =>
                      Result.X (MIP.Choice (Lines, Lot, Line)) = 1.0),
                   Name & ": a lot without a line");
            for Line in 1 .. Lines loop
               Here := Result.X (MIP.Choice (Lines, Lot, Line));
               Sum := Sum + Cost (Lot, Line) * Here;
               Used (Line) := Used (Line) + Load (Lot, Line) * Here;
            end loop;
         end loop;
         Check (abs (Sum - Result.Objective) <= 1.0E-6
                and then (for all Line in 1 .. Lines =>
                            Used (Line) <= Capacity (Line) + 1.0E-6),
                Name & ": a line with too many lots, or another cost");
      end Check_Lots;
   begin
      for Lot in 1 .. Lots loop
         for Line in 1 .. Lines loop
            Cost (Lot, Line) := Coeff_Float (Int (1, 20));
            Load (Lot, Line) := Coeff_Float (Int (1, 9));
         end loop;
      end loop;
      for Line in 1 .. Lines loop
         Capacity (Line) := Coeff_Float (Int (4, 14));
      end loop;
      Go_On (1, Capacity, 0.0);
      Set_Random (Model.Linear);  --  Nothing of this may stay.
      MIP.Set_Lot_Assignment (Cost, Load, Capacity, Model);
      MIP.Solve (Model, Work, Result);
      Check
        ((if Best < 1.0E9
          then Result.Status = Optimal_Verified
            and then abs (Result.Objective - Best) <= 1.0E-6
          else Result.Status = Infeasible_Verified),
         Name & ": " & Result.Status'Image & Result.Objective'Image
         & ", not" & Best'Image);
      if Result.Status = Optimal_Verified then
         Check_Lots;
      end if;
      Add_Up (Result);
   end Try_Lots;

   --  Too hard for most answers: this is about the numbers on the way, none
   --  of which may overflow. The status passes the check that it has passed
   --  in the solver.
   procedure Try_Extreme (Number : Positive) is
   begin
      Seed (Number);
      declare
         N      : constant Index := Int (1, 6);
         M      : constant Index := Int (1, 6);
         Model  : Mixed_Problem (N, M);
         Work   : MIP.Workspace (N, M, Max_Nodes => 10);
         Result : Mixed_Solution (N);
      begin
         Set_Extreme (Model.Linear);
         for J in 1 .. N loop
            Model.Is_Integer (J) := Chance (60);
            if Model.Is_Integer (J) then
               Model.Linear.Lower (J) :=
                 (if Chance (50) then 0.0 else -(10.0 ** Int (0, 9)));
               Model.Linear.Upper (J) := 10.0 ** Int (0, 9);
            end if;
         end loop;
         MIP.Solve (Model, Work, Result, Max_Solves => 20);
         Check (MIP.Is_Proved (Model, Result, Default_Tolerances),
                "extreme MIP" & Number'Image & ": " & Result.Status'Image);
      end;
   end Try_Extreme;

   procedure Try (Number : Positive) is
   begin
      Try_Any (Number);
      Try_Row (Number);
      Try_Far (Number);
      Try_Heavy (Number);
      Try_Hard (Number);
      Try_Extreme (Number);
      Try_Knapsack (Number);
      Seed (Number);
      Try_Lots (Number, Lots => Int (1, 5), Lines => Int (1, 3));
   end Try;

   --  Stock of 100 and pieces of 45, 36, 31 and 14 (P. C. Gilmore and
   --  R. E. Gomory's kind of example): the patterns by hand, and an answer
   --  that the lengths alone show to be the best
   procedure Test_Cutting is
      use MIP;
      Pieces   : constant Length_Vector := [45, 36, 31, 14];
      Demand   : constant Count_Vector := [97, 610, 395, 211];
      Patterns : Pattern_Table (1 .. 60, 1 .. 4);
      Last     : Dimension;
      Is_All   : Boolean;
   begin
      Make_Patterns (100, Pieces, 0, Patterns, Last, Is_All);
      Check (Is_All, "not all patterns");
      for K in 1 .. Last loop
         declare
            Used : Natural := 0;
         begin
            for P in Pieces'Range loop
               Used := Used + Patterns (K, P) * Pieces (P);
            end loop;
            Check (Used in 100 - 13 .. 100,
                   "a pattern with room for another piece");
            for L in 1 .. K - 1 loop
               Check ((for some P in Pieces'Range =>
                         Patterns (K, P) /= Patterns (L, P)),
                      "the same pattern twice");
            end loop;
         end;
         declare
            Uses : constant Count := Most_Uses (Patterns, Demand, K);
         begin
            Check
              ((for all P in Pieces'Range =>
                  Patterns (K, P) = 0
                  or else Uses * Patterns (K, P) >= Demand (P))
               and then
               (for some P in Pieces'Range =>
                  Patterns (K, P) > 0
                  and then (Uses - 1) * Patterns (K, P) < Demand (P))
               and then Most_Uses (Patterns, [0, 0, 0, 0], K) = 0,
               "how often a pattern can be of use");
         end;
      end loop;

      declare
         Model  : Mixed_Problem (Last, 4);
         Work   : MIP.Workspace (Last, 4, Max_Nodes => 200);
         Result : Mixed_Solution (Last);
         Total  : Long_Float;
      begin
         Set_Random (Model.Linear);  --  Nothing of this may stay.
         Set_Cutting_Stock (Patterns, Demand, Model);
         MIP.Solve (Model, Work, Result);
         Check (Result.Status = Optimal_Verified
                and then abs (Result.Objective - 453.0) <= 1.0E-6,
                "cutting stock: " & Result.Status'Image
                & Result.Objective'Image);
         for P in Demand'Range loop
            Total := 0.0;
            for K in 1 .. Last loop
               Total := Total + Long_Float (Patterns (K, P)) * Result.X (K);
            end loop;
            Check (Total >= Long_Float (Demand (P)), "too few pieces");
         end loop;
      end;

      --  Each cut takes 5: a piece of 45 and one of 10 are 50 and 15 long,
      --  and the last cut can fall behind the end of the stock.
      declare
         Few : Pattern_Table (1 .. 9, 1 .. 2);
      begin
         Make_Patterns (100, [45, 10], 5, Few, Last, Is_All);
         Check (Is_All and then Last > 0
                and then
                (for all K in 1 .. Last =>
                   Few (K, 1) * 50 + Few (K, 2) * 15 in 105 - 14 .. 105),
                "the width of the cuts");
      end;
      declare
         Few : Pattern_Table (1 .. 3, 1 .. 4);
      begin
         Make_Patterns (100, Pieces, 0, Few, Last, Is_All);
         Check (not Is_All and then Last <= 2, "a table that is too small");
      end;
      Make_Patterns (100, Pieces, 0, Patterns, Last, Is_All, Max_Steps => 5);
      Check (not Is_All, "a search that ends early");

      --  As many pieces as a Count can be, and one more
      declare
         Few : Pattern_Table (1 .. 3, 1 .. 1);
      begin
         Make_Patterns (Count'Last, [1], 0, Few, Last, Is_All);
         Check (Is_All and then Last = 1 and then Few (1, 1) = Count'Last,
                "the most pieces in a pattern");
         Make_Patterns (Count'Last, [2], 0, Few, Last, Is_All);
         Check (Is_All and then Few (1, 1) = Count'Last / 2,
                "half as many pieces");
         Make_Patterns (Count'Last + 1, [1], 0, Few, Last, Is_All);
         Check (not Is_All, "more pieces than a pattern can have");
         Make_Patterns (100, [60], 0, Few, Last, Is_All, Max_Steps => 0);
         Check (not Is_All and then Last = 0, "a search without a step");
      end;

      --  No pattern has a piece that is longer than the stock, and no pattern
      --  is empty.
      declare
         Few : Pattern_Table (1 .. 20, 1 .. 2);
      begin
         Make_Patterns (100, [10, 101], 0, Few, Last, Is_All);
         Check (Is_All and then Last = 1
                and then Few (1, 1) = 10 and then Few (1, 2) = 0,
                "a piece that is too long");
         Make_Patterns (100, [102, 101], 0, Few, Last, Is_All);
         Check (Is_All and then Last = 0, "only pieces that are too long");
      end;

      --  The same patterns, also when the longest pieces come last
      declare
         Total : Dimension;
         Other : Pattern_Table (1 .. 60, 1 .. 4);
      begin
         Make_Patterns (100, Pieces, 0, Patterns, Total, Is_All);
         Make_Patterns (100, [14, 31, 36, 45], 0, Other, Last, Is_All);
         Check
           (Is_All and then Last = Total
            and then
            (for all K in 1 .. Last =>
               (for some L in 1 .. Last =>
                  (for all P in 1 .. 4 =>
                     Other (K, P) = Patterns (L, 5 - P)))),
            "the pieces the other way round:" & Last'Image & " patterns, not"
            & Total'Image);
      end;
   end Test_Cutting;

   procedure Run is
   begin
      Test_Fractions;
      Test_Mixed;
      Test_Sizes;
      Test_Few_Pivots;
      Test_Other_Problem;
      Test_Difficulties;
      Test_Undecided;
      Test_Halves;
      Test_Search;
      Test_Cutting;
      if Checks_Contracts then
         for Number in 1 .. 5 loop
            Try (Number);
         end loop;
      else
         for Number in 1 .. 10_000 loop
            Try (Number);
         end loop;
         Check (Nodes <= 172_100 and then Pivots <= 193_100,
                "a slower search:" & Nodes'Image & " nodes," & Pivots'Image
                & " pivots");
         Check (Unsolved <= 2,
                "problems without an answer:" & Unsolved'Image);
         Check (Stops >= 27_000 and then Points >= 15_000,
                "parts with a limit:" & Stops'Image & ", with a point:"
                & Points'Image);
      end if;
      Report ("mip");
   end Run;

end MIP_Tests;
