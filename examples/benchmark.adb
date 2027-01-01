pragma Ada_2022;

with Ada.Long_Float_Text_IO;
with Ada.Numerics.Float_Random;
with Ada.Real_Time;
with Ada.Text_IO;
with Optimization.Flow;
with Optimization.LP;
with Optimization.MIP;
with Optimization.QP;
with Optimization.Types;

--  How long the solvers take for random problems of some sizes: averages over
--  a few problems, with the check of the certificates. Every run solves the
--  same problems. The heap is for this program, which has problems of many
--  sizes; the solvers do not use it.
procedure Benchmark is
   use Ada.Numerics.Float_Random;
   use Ada.Real_Time;
   use Ada.Text_IO;
   use Optimization;
   use Optimization.Types;

   Source : Generator;

   function Between (Low, High : Long_Float) return Long_Float is
     (Low + (High - Low) * Long_Float (Random (Source)));

   function Whole_Between (Low, High : Long_Float) return Long_Float is
     (Long_Float'Rounding (Between (Low, High)));

   procedure Put_Time (Problem : String; Total : Time_Span; Runs : Positive)
   is
   begin
      Put (Problem);
      Set_Col (52);
      Ada.Long_Float_Text_IO.Put
        (Long_Float (To_Duration (Total) * 1000) / Long_Float (Runs),
         Fore => 4, Aft => 3, Exp => 0);
      Put_Line (" ms");
   end Put_Time;

   procedure Check (Status : Solve_Status) is
   begin
      if Status /= Optimal_Verified then
         raise Program_Error with "a problem ended with " & Status'Image;
      end if;
   end Check;

   procedure Time_Assignments (Size, Runs : Positive) is
      type Cost_Access is access Cost_Matrix;
      Cost   : constant Cost_Access := new Cost_Matrix (1 .. Size, 1 .. Size);
      Work   : Flow.Assignment_Workspace (Size);
      Answer : Assignment (Size, Size);
      Start  : Time;
      Total  : Time_Span := Time_Span_Zero;
   begin
      for Run in 1 .. Runs loop
         for I in 1 .. Size loop
            for J in 1 .. Size loop
               Cost (I, J) := Cost_Value (Between (0.0, 1.0E6));
            end loop;
         end loop;
         Start := Clock;
         Flow.Solve_Assignment (Cost.all, Work, Answer);
         Total := Total + (Clock - Start);
      end loop;
      Put_Time ("assignment," & Size'Image & " x" & Size'Image, Total, Runs);
   end Time_Assignments;

   --  The most profit from products that share scarce resources, or the least
   --  cost of a mixture that has enough of everything
   type Linear_Kind is (Profit, Mixture);

   procedure Time_Linear_Programs
     (Kind : Linear_Kind; Num_Vars, Num_Rows, Runs : Positive)
   is
      type Problem_Access is access LP.Dense_Problem;
      type Workspace_Access is access LP.Workspace;
      Model  : constant Problem_Access :=
        new LP.Dense_Problem (Num_Vars, Num_Rows);
      Work   : constant Workspace_Access :=
        new LP.Workspace (Num_Vars, Num_Rows);
      Result : LP.Solve_Result (Num_Vars, Num_Rows);
      Start  : Time;
      Total  : Time_Span := Time_Span_Zero;
   begin
      Model.Sense := (if Kind = Profit then Maximize else Minimize);
      for Run in 1 .. Runs loop
         for J in 1 .. Num_Vars loop
            Model.Cost (J) := Between (1.0, 10.0);
            if Kind = Profit then
               Model.Upper (J) := Between (5.0, 50.0);
            end if;
         end loop;
         for I in 1 .. Num_Rows loop
            for J in 1 .. Num_Vars loop
               Model.A (I, J) :=
                 (if Between (0.0, 1.0) < 0.3 then Between (0.1, 5.0)
                  else 0.0);
            end loop;
            if Kind = Profit then
               Model.Row_Max (I) := Between (50.0, 500.0);
            else
               Model.Row_Min (I) := Between (50.0, 500.0);
            end if;
         end loop;
         Start := Clock;
         LP.Solve (Model.all, Work.all, Result);
         Total := Total + (Clock - Start);
         Check (Result.Status);
      end loop;
      Put_Time
        ((if Kind = Profit then "profit," else "mixture,") & Num_Vars'Image
         & " variables," & Num_Rows'Image & " rows", Total, Runs);
   end Time_Linear_Programs;

   --  Each problem once from nothing, and once more with costs that have
   --  changed a little, from the answer before
   procedure Time_Quadratic_Programs (Num_Vars, Num_Rows, Runs : Positive) is
      type Problem_Access is access QP.Quadratic_Problem;
      type Workspace_Access is access QP.Workspace;
      Model  : constant Problem_Access :=
        new QP.Quadratic_Problem (Num_Vars, Num_Rows);
      Work   : constant Workspace_Access :=
        new QP.Workspace (Num_Vars, Num_Rows);
      Result : QP.Solve_Result (Num_Vars, Num_Rows);
      Root   : Matrix (1 .. Num_Vars, 1 .. Num_Vars);
      Sum    : Long_Float;
      Start  : Time;
      Total  : Time_Span := Time_Span_Zero;
      Again  : Time_Span := Time_Span_Zero;
      Name   : constant String :=
        "quadratic program," & Num_Vars'Image & " variables,"
        & Num_Rows'Image & " rows";
   begin
      for Run in 1 .. Runs loop
         --  Q = Root' * Root, and a little more on the diagonal
         for I in 1 .. Num_Vars loop
            for J in 1 .. Num_Vars loop
               Root (I, J) :=
                 (if Between (0.0, 1.0) < 0.4 then Between (-1.0, 1.0)
                  else 0.0);
            end loop;
         end loop;
         for I in 1 .. Num_Vars loop
            for J in 1 .. I loop
               Sum := (if I = J then 0.1 else 0.0);
               for K in 1 .. Num_Vars loop
                  Sum := Sum + Root (K, I) * Root (K, J);
               end loop;
               Model.Q (I, J) := Sum;
               Model.Q (J, I) := Sum;
            end loop;
         end loop;
         Model.Linear.Lower := [others => -1.0];
         Model.Linear.Upper := [others => 1.0];
         for J in 1 .. Num_Vars loop
            Model.Linear.Cost (J) := Between (-10.0, 10.0);
         end loop;
         for I in 1 .. Num_Rows loop
            for J in 1 .. Num_Vars loop
               Model.Linear.A (I, J) := Between (-1.0, 1.0);
            end loop;
            Model.Linear.Row_Max (I) := Between (0.1, 2.0);
            Model.Linear.Row_Min (I) := -Model.Linear.Row_Max (I);
         end loop;
         Start := Clock;
         QP.Solve (Model.all, Work.all, Result);
         Total := Total + (Clock - Start);
         Check (Result.Status);

         for J in 1 .. Num_Vars loop
            Model.Linear.Cost (J) :=
              Model.Linear.Cost (J) + Between (-0.1, 0.1);
         end loop;
         Start := Clock;
         QP.Solve_Again (Model.all, Work.all, Result);
         Again := Again + (Clock - Start);
         Check (Result.Status);
      end loop;
      Put_Time (Name, Total, Runs);
      Put_Time ("   again with other costs", Again, Runs);
   end Time_Quadratic_Programs;

   --  Items to take or to leave, with limits for weight, volume and so on
   procedure Time_Knapsacks (Num_Items, Num_Limits, Runs : Positive) is
      Model  : Mixed_Problem (Num_Items, Num_Limits);
      Work   : MIP.Workspace (Num_Items, Num_Limits, Num_Items + 1);
      Result : Mixed_Solution (Num_Items);
      Start  : Time;
      Total  : Time_Span := Time_Span_Zero;
   begin
      Model.Is_Integer := [others => True];
      Model.Linear.Sense := Maximize;
      Model.Linear.Upper := [others => 1.0];
      Model.Linear.Row_Max := [others => 15.0 * Long_Float (Num_Items)];
      for Run in 1 .. Runs loop
         for J in 1 .. Num_Items loop
            Model.Linear.Cost (J) := Whole_Between (10.0, 100.0);
            for I in 1 .. Num_Limits loop
               Model.Linear.A (I, J) := Whole_Between (5.0, 100.0);
            end loop;
         end loop;
         Start := Clock;
         MIP.Solve (Model, Work, Result);
         Total := Total + (Clock - Start);
         Check (Result.Status);
      end loop;
      Put_Time
        ("0-1 knapsack," & Num_Items'Image & " items,"
         & Num_Limits'Image & " limits", Total, Runs);
   end Time_Knapsacks;
begin
   Reset (Source, 7);
   Time_Assignments (Size => 16, Runs => 500);
   Time_Assignments (Size => 64, Runs => 200);
   Time_Assignments (Size => 256, Runs => 20);
   Time_Linear_Programs (Profit, Num_Vars => 10, Num_Rows => 10, Runs => 500);
   Time_Linear_Programs (Profit, Num_Vars => 50, Num_Rows => 30, Runs => 200);
   Time_Linear_Programs
     (Profit, Num_Vars => 100, Num_Rows => 100, Runs => 50);
   Time_Linear_Programs
     (Profit, Num_Vars => 300, Num_Rows => 200, Runs => 10);
   Time_Linear_Programs
     (Mixture, Num_Vars => 100, Num_Rows => 100, Runs => 50);
   Time_Linear_Programs
     (Mixture, Num_Vars => 300, Num_Rows => 200, Runs => 10);
   Time_Quadratic_Programs (Num_Vars => 10, Num_Rows => 10, Runs => 500);
   Time_Quadratic_Programs (Num_Vars => 30, Num_Rows => 30, Runs => 100);
   Time_Quadratic_Programs (Num_Vars => 100, Num_Rows => 50, Runs => 20);
   Time_Knapsacks (Num_Items => 20, Num_Limits => 2, Runs => 100);
   Time_Knapsacks (Num_Items => 30, Num_Limits => 5, Runs => 50);
   Time_Knapsacks (Num_Items => 40, Num_Limits => 5, Runs => 20);
end Benchmark;
