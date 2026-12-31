pragma Ada_2022;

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

   --  The best value over all whole numbers within the bounds, for a problem
   --  in which every variable is an integer; Found is False if there is none.
   procedure Try_All
     (Model : Mixed_Problem; Best : out Long_Float; Found : out Boolean)
   is
      P     : Dense_Problem renames Model.Linear;
      X     : Vector (1 .. Model.Num_Vars) := [others => 0.0];
      Value : Long_Float;
      Sum   : Long_Float;
      Good  : Boolean;
      Last  : Natural;
   begin
      Best := 0.0;
      Found := False;
      for J in X'Range loop
         X (J) := P.Lower (J);
      end loop;
      loop
         Good := True;
         for I in 1 .. Model.Num_Rows loop
            Sum := 0.0;
            for J in X'Range loop
               Sum := Sum + P.A (I, J) * X (J);
            end loop;
            Good := Good and then Sum in P.Row_Min (I) .. P.Row_Max (I);
         end loop;
         if Good then
            Value := 0.0;
            for J in X'Range loop
               Value := Value + P.Cost (J) * X (J);
            end loop;
            if not Found
              or else (if P.Sense = Minimize then Value < Best
                       else Value > Best)
            then
               Best := Value;
            end if;
            Found := True;
         end if;

         --  The next combination
         Last := 0;
         for J in X'Range loop
            if X (J) < P.Upper (J) then
               X (J) := X (J) + 1.0;
               Last := J;
               exit;
            end if;
            X (J) := P.Lower (J);
         end loop;
         exit when Last = 0;
      end loop;
   end Try_All;

   procedure Test_Random is
      Best  : Long_Float;
      Found : Boolean;
   begin
      for Number in 1 .. 50 loop
         declare
            N      : constant Index := Int (1, 5);
            M      : constant Dimension := Int (0, 5);
            Name   : constant String := "random MIP" & Number'Image;
            Model  : Mixed_Problem (N, M);
            Work   : MIP.Workspace (N, M, Max_Nodes => 40);
            Result : Mixed_Solution (N);
         begin
            Set_Random (Model.Linear);
            Model.Is_Integer := [others => True];
            for J in 1 .. N loop
               if not Has_Lower (Model.Linear.Lower (J)) then
                  Model.Linear.Lower (J) := -2.0;
               end if;
               Model.Linear.Upper (J) :=
                 Model.Linear.Lower (J) + Long_Float (Int (0, 5));
            end loop;
            Try_All (Model, Best, Found);
            MIP.Solve (Model, Work, Result);
            Check
              (Result.Status
                 = (if Found then Optimal_Verified else Infeasible_Verified),
               Name & ": " & Result.Status'Image);
            if Found and then Result.Status = Optimal_Verified then
               Check (abs (Result.Objective - Best) <= 1.0E-6,
                      Name & ":" & Result.Objective'Image & ", not"
                      & Best'Image);
            end if;

            --  One node after the other: an answer is never wrong.
            for Limit in 0 .. Integer'Min (Result.Nodes, 6) loop
               MIP.Solve (Model, Work, Result, Max_Solves => Limit);
               Check (Result.Nodes <= Limit, Name & ": too many nodes");
               Check
                 ((case Result.Status is
                     when Optimal_Verified    =>
                       Found and then abs (Result.Objective - Best) <= 1.0E-6,
                     when Feasible_Suboptimal =>
                       Found
                       and then
                       (if Model.Linear.Sense = Minimize
                        then Result.Objective >= Best - 1.0E-6
                          and then Result.Dual_Bound <= Best + 1.0E-6
                        else Result.Objective <= Best + 1.0E-6
                          and then Result.Dual_Bound >= Best - 1.0E-6),
                     when Infeasible_Verified => not Found,
                     when Iteration_Limit     => True,
                     when others              => False),
                  Name & ": " & Result.Status'Image & " after"
                  & Limit'Image & " nodes");
            end loop;
         end;
      end loop;
   end Test_Random;

   --  Whole numbers and others together, against the linear program for each
   --  value of the only integer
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
      Check (Result.Status = Unbounded_Verified, "an unbounded MIP: "
             & Result.Status'Image);

      --  The largest bounds of an integer, and those beyond, one at a time
      Model.Linear.Lower (1) := -Max_Integer;
      Model.Linear.Upper (1) := Max_Integer;
      Check (Is_Valid (Model), "the largest bounds of an integer");
      Model.Linear.Upper (1) := No_Bound;
      MIP.Solve (Model, Work, Result);
      Check (Result.Status = Invalid_Model, "an integer without a bound");
      Model.Linear.Upper (1) := Max_Integer + 1.0;
      Check (not Is_Valid (Model), "an integer that is too large");
      Model.Linear.Upper (1) := Max_Integer;
      Model.Linear.Lower (1) := -Max_Integer - 1.0;
      Check (not Is_Valid (Model), "an integer that is too small");
      Model.Linear.Lower (1) := 0.0;
      Model.Linear.Upper (2) := -1.0;
      Check (not Is_Valid (Model), "a linear program that is wrong");
   end Test_Mixed;

   procedure Test_Knapsack is
      N : constant := 8;
   begin
      for Number in 1 .. 20 loop
         declare
            Capacity      : constant Positive := Int (10, 40);
            Value, Weight : Coeff_Vector (1 .. N);
            Copies        : Match_Vector (1 .. N);
            Model         : Mixed_Problem (N, 1);
            Work          : MIP.Workspace (N, 1, Max_Nodes => 60);
            Result        : Mixed_Solution (N);
            Best          : array (0 .. Capacity) of Long_Float :=
              [others => 0.0];
            Weight_Of     : Positive;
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
            MIP.Set_Knapsack
              (Value, Weight, Copies, Coeff_Float (Capacity), Model);
            MIP.Solve (Model, Work, Result);
            Check (Result.Status = Optimal_Verified
                   and then abs (Result.Objective - Best (Capacity)) <= 1.0E-6,
                   "knapsack" & Number'Image & ": " & Result.Status'Image
                   & Result.Objective'Image & ", not"
                   & Best (Capacity)'Image);
         end;
      end loop;
   end Test_Knapsack;

   procedure Test_Lots is
      Lots  : constant := 5;
      Lines : constant := 3;
      Cost, Load : Matrix (1 .. Lots, 1 .. Lines);
      Capacity   : Coeff_Vector (1 .. Lines);
      Model      : Mixed_Problem (Lots * Lines, Lots + Lines);
      Work       : MIP.Workspace (Lots * Lines, Lots + Lines, 40);
      Result     : Mixed_Solution (Lots * Lines);
      Best       : Long_Float;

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
      procedure Check_Lots (Name : String) is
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
      for Number in 1 .. 12 loop
         for Lot in 1 .. Lots loop
            for Line in 1 .. Lines loop
               Cost (Lot, Line) := Coeff_Float (Int (1, 20));
               Load (Lot, Line) := Coeff_Float (Int (1, 9));
            end loop;
         end loop;
         for Line in 1 .. Lines loop
            Capacity (Line) := Coeff_Float (Int (4, 14));
         end loop;
         Best := 1.0E9;
         Go_On (1, Capacity, 0.0);
         MIP.Set_Lot_Assignment (Cost, Load, Capacity, Model);
         MIP.Solve (Model, Work, Result);
         Check
           ((if Best < 1.0E9
             then Result.Status = Optimal_Verified
               and then abs (Result.Objective - Best) <= 1.0E-6
             else Result.Status = Infeasible_Verified),
            "lots" & Number'Image & ": " & Result.Status'Image
            & Result.Objective'Image & ", not" & Best'Image);
         if Result.Status = Optimal_Verified then
            Check_Lots ("lots" & Number'Image);
         end if;
      end loop;
   end Test_Lots;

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
      end loop;

      declare
         Model  : Mixed_Problem (Last, 4);
         Work   : MIP.Workspace (Last, 4, Max_Nodes => 200);
         Result : Mixed_Solution (Last);
         Total  : Long_Float;
      begin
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
   end Test_Cutting;

   --  A pool with a single place still gives answers that are right, if not
   --  the best.
   procedure Test_Small_Pool is
   begin
      for Number in 1 .. 20 loop
         declare
            N      : constant Index := Int (2, 5);
            M      : constant Dimension := Int (1, 4);
            Name   : constant String := "small pool" & Number'Image;
            Model  : Mixed_Problem (N, M);
            Work   : MIP.Workspace (N, M, Max_Nodes => 1);
            Result : Mixed_Solution (N);
            Best   : Long_Float;
            Found  : Boolean;
         begin
            Set_Random (Model.Linear);
            Model.Is_Integer := [others => True];
            Model.Linear.Lower := [others => 0.0];
            Model.Linear.Upper := [others => 4.0];
            Try_All (Model, Best, Found);
            MIP.Solve (Model, Work, Result);
            Check
              ((case Result.Status is
                  when Optimal_Verified    =>
                    Found and then abs (Result.Objective - Best) <= 1.0E-6,
                  when Feasible_Suboptimal => Found,
                  when Infeasible_Verified => not Found,
                  when Numerical_Difficulties => True,
                  when others              => False),
               Name & ": " & Result.Status'Image);
         end;
      end loop;
   end Test_Small_Pool;

   procedure Run is
   begin
      Seed (4);
      Test_Random;
      Test_Mixed;
      Test_Knapsack;
      Test_Lots;
      Test_Cutting;
      Test_Small_Pool;
      Report ("mip");
   end Run;

end MIP_Tests;
