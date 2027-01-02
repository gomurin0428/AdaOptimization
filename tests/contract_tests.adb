pragma Ada_2022;

with Ada.Assertions;
with Ada.Exceptions;
with Ada.Strings.Fixed;
with Ada.Strings.Maps.Constants;
with Ada.Strings.Unbounded;
with Optimization.Certificates;
with Optimization.Flow;
with Optimization.LP;
with Optimization.MIP;
with Optimization.QP;
with Optimization.Sparse;
with Optimization.Spec.Flow;
with Optimization.Spec.Mixed;
with Optimization.Types;
with Test_Support;

package body Contract_Tests is
   use Ada.Strings.Unbounded;
   use Optimization;
   use Optimization.Types;
   use Test_Support;

   ---------------------------
   -- Sizes that do not fit --
   ---------------------------

   --  Each call below is written once, with sizes that fit. Refuse_Others
   --  makes it like that, and then again with one after the other of the
   --  sizes in Near and Above changed by one. The precondition of the
   --  subprogram has to refuse all of those, before anything else happens.

   Change     : Integer range -1 .. 1 := 0;
   Chosen     : Positive := 1;
   Place      : Natural := 0;
   Is_Changed : Boolean := False;

   function Near (Right : Natural) return Integer is
   begin
      Place := Place + 1;
      if Place /= Chosen then
         return Right;
      end if;
      Is_Changed := True;
      return Right + Change;
   end Near;

   --  For what may be less, and for the first index of an array
   function Above (Right : Natural) return Integer is
     (if Change > 0 then Near (Right) else Right);

   --  The unit that has the contract of the call
   Unit : Unbounded_String;

   procedure Expect (Name : String) is
   begin
      Unit := To_Unbounded_String ("optimization-" & Name & ".ads:");
   end Expect;

   --  The line of the precondition in that unit that failed, or 0 if the
   --  message is about something else
   function Failed_Line (Message : String) return Natural is
      use Ada.Strings;
      Text   : constant String := "precondition from " & To_String (Unit);
      Start  : constant Natural := Fixed.Index (Message, Text);
      First  : Positive;
      Last   : Natural;
   begin
      if Start = 0 then
         return 0;
      end if;
      Fixed.Find_Token
        (Message (Start + Text'Length .. Message'Last),
         Maps.Constants.Decimal_Digit_Set, Inside, First, Last);
      return Natural'Value (Message (First .. Last));
   end Failed_Line;

   --  Makes the call with this number
   type Caller is access procedure (Number : Positive);

   procedure Refuse_Others (Call : Caller; Calls : Positive; Name : String) is
      First, Last : Natural := 0;  --  lines of the contracts that refused

      procedure Try (Number : Positive) is
         Text : constant String :=
           Name & Number'Image & ", size" & Chosen'Image & Change'Image;
         Line : Natural;
      begin
         Place := 0;
         Is_Changed := False;
         Call (Number);
         Check (not Is_Changed, Text & " is not refused");
      exception
         when E : Ada.Assertions.Assertion_Error =>
            Line := Failed_Line (Ada.Exceptions.Exception_Message (E));
            Check
              (Is_Changed and then Line > 0,
               Text & ": " & Ada.Exceptions.Exception_Message (E));
            First := (if First = 0 then Line else Natural'Min (First, Line));
            Last := Natural'Max (Last, Line);
      end Try;
   begin
      for Number in 1 .. Calls loop
         First := 0;
         Last := 0;
         for Is_More in Boolean loop
            Change := (if Is_More then 1 else -1);
            Chosen := 1;
            loop
               Try (Number);
               exit when Chosen > Place;
               Chosen := Chosen + 1;
            end loop;
         end loop;

         --  If the subprogram let a size pass, the contract of another one
         --  that it calls can still refuse it.
         Check
           (Last - First < 12,
            Name & Number'Image & " is refused by lines" & First'Image
            & " and" & Last'Image);
      end loop;
   end Refuse_Others;

   --  What the calls return
   Is_True : Boolean;
   Value   : Finite_Float;

   N : constant := 2;  --  variables
   M : constant := 3;  --  rows

   procedure With_Point (Number : Positive) is
      Model : Dense_Problem (N, M);
      Round : Quadratic_Problem (N, M);
      Whole : Mixed_Problem (N, M);
      X     : constant Vector (Above (1) .. Near (N)) := [others => 0.0];
   begin
      Expect ("certificates");
      case Number is
         when 1      =>
            Is_True := Certificates.Verify_Feasible (Model, X);
         when 2      =>
            Value := Certificates.Objective_Of (Model, X);
         when 3      =>
            Is_True := Certificates.Verify_Objective (Model, X, 0.0, 1.0E-7);
         when 4      =>
            Value := Certificates.Objective_Of (Round, X);
         when 5      =>
            Is_True := Certificates.Verify_Objective (Round, X, 0.0, 1.0E-7);
         when 6      =>
            Is_True := Certificates.Verify_Nonconvex (Round, X);
         when 7      =>
            Expect ("mip");
            Is_True := MIP.Is_Feasible_Point
              (Whole, X, 0.0, Default_Tolerances);
         when others =>
            Expect ("types");
            Is_True := Has_Whole_Numbers (Whole, X);
      end case;
   end With_Point;

   procedure With_Row (Number : Positive) is
      pragma Unreferenced (Number);
      Model : Dense_Problem (N, M);
      X     : constant Vector (Above (1) .. Near (N)) := [others => 0.0];
   begin
      Expect ("certificates");
      Is_True := Certificates.Verify_Row
        (Model, X, Above (M), Default_Tolerances);
   end With_Row;

   procedure Choose_Row (Number : Positive) is
      Model : Dense_Problem (N, M);
      Whole : Mixed_Problem (N, M);
   begin
      if Number = 1 then
         Expect ("certificates");
         Is_True := Certificates.Verify_Out_Of_Reach
           (Model, Above (M), Default_Tolerances);
      else
         Expect ("types");
         Is_True := Is_Whole_Row (Whole, Above (M));
      end if;
   end Choose_Row;

   procedure With_Ray (Number : Positive) is
      Model : Dense_Problem (N, M);
      Round : Quadratic_Problem (N, M);
      X     : constant Vector (Above (1) .. Near (N)) := [others => 0.0];
      Ray   : constant Vector (Above (1) .. Near (N)) := [others => 0.0];
   begin
      Expect ("certificates");
      if Number = 1 then
         Is_True := Certificates.Verify_Unbounded (Model, X, Ray);
      else
         Is_True := Certificates.Verify_Unbounded (Round, X, Ray);
      end if;
   end With_Ray;

   procedure With_Multipliers (Number : Positive) is
      Model : Dense_Problem (N, M);
      Y     : constant Vector (Above (1) .. Near (M)) := [others => 0.0];
   begin
      Expect ("certificates");
      if Number = 1 then
         Certificates.Get_Dual_Bound (Model, Y, 1.0E-7, Value, Is_True);
      else
         Is_True := Certificates.Verify_Infeasible (Model, Y);
      end if;
   end With_Multipliers;

   procedure With_Both (Number : Positive) is
      pragma Unreferenced (Number);
      Round : Quadratic_Problem (N, M);
      X     : constant Vector (Above (1) .. Near (N)) := [others => 0.0];
      Y     : constant Vector (Above (1) .. Near (M)) := [others => 0.0];
   begin
      Expect ("certificates");
      Certificates.Get_Dual_Bound (Round, X, Y, 1.0E-7, Value, Is_True);
   end With_Both;

   procedure With_Answer (Number : Positive) is
      Model  : Dense_Problem (N, M);
      Round  : Quadratic_Problem (N, M);
      Answer : Solution (Near (N), Near (M));
   begin
      Expect ("certificates");
      case Number is
         when 1      =>
            Is_True := Certificates.Verify_LP_Optimal (Model, Answer);
         when 2      =>
            Is_True := Certificates.Verify_Infeasible (Model, Answer);
         when 3      =>
            Is_True := Certificates.Verify_Unbounded (Model, Answer);
         when 4      =>
            Is_True := Certificates.Verify_QP_Optimal (Round, Answer);
         when 5      =>
            Certificates.Certify (Model, Answer);
         when 6      =>
            Certificates.Certify (Round, Answer);
         when 7      =>
            Expect ("lp");
            Is_True := LP.Is_Proved (Model, Answer, Default_Tolerances);
         when others =>
            Expect ("qp");
            Is_True := QP.Is_Proved (Round, Answer, Default_Tolerances);
      end case;
   end With_Answer;

   procedure Solve_LP (Number : Positive) is
      Model  : Dense_Problem (N, M);
      Work   : LP.Workspace (Near (N), Near (M));
      Answer : Solution (Near (N), Near (M));
   begin
      Expect ("lp");
      case Number is
         when 1      =>
            LP.Solve (Model, Work, Answer, Max_Iterations => 0);
         when 2      =>
            LP.Solve_Again (Model, Work, Answer, Max_Iterations => 0);
         when others =>
            LP.Continue (Model, Work, Answer, Max_Iterations => 0);
      end case;
   end Solve_LP;

   procedure Solve_QP (Number : Positive) is
      Model  : Quadratic_Problem (N, M);
      Work   : QP.Workspace (Near (N), Near (M));
      Answer : Solution (Near (N), Near (M));
   begin
      Expect ("qp");
      case Number is
         when 1      =>
            QP.Solve (Model, Work, Answer, Max_Iterations => 0);
         when 2      =>
            QP.Solve_Again (Model, Work, Answer, Max_Iterations => 0);
         when others =>
            QP.Continue (Model, Work, Answer, Max_Iterations => 0);
      end case;
   end Solve_QP;

   procedure Solve_MIP (Number : Positive) is
      Model  : Mixed_Problem (N, M);
      Work   : MIP.Workspace (Near (N), Near (M), 4);
      Answer : Mixed_Solution (Near (N));
   begin
      Expect ("mip");
      if Number = 1 then
         MIP.Solve (Model, Work, Answer);
      else
         MIP.Continue (Model, Work, Answer);
      end if;
   end Solve_MIP;

   procedure Check_MIP (Number : Positive) is
      pragma Unreferenced (Number);
      Model  : Mixed_Problem (N, M);
      Answer : Mixed_Solution (Near (N));
   begin
      Expect ("mip");
      Is_True := MIP.Is_Proved (Model, Answer, Default_Tolerances);
   end Check_MIP;

   procedure Make_Knapsack (Number : Positive) is
      pragma Unreferenced (Number);
      Worth  : constant Coeff_Vector (Above (1) .. Near (N)) :=
        [others => 1.0];
      Weight : constant Coeff_Vector (Above (1) .. Near (N)) :=
        [others => 1.0];
      Copies : constant Match_Vector (Above (1) .. Near (N)) := [others => 1];
      Model  : Mixed_Problem (N, Near (1));
   begin
      Expect ("mip");
      MIP.Set_Knapsack (Worth, Weight, Copies, 1.0, Model);
   end Make_Knapsack;

   procedure Make_Lots (Number : Positive) is
      Cost     : constant Matrix (Above (1) .. Near (2),
                                  Above (1) .. Near (3)) :=
        [others => [others => 1.0]];
      Load     : constant Matrix (Above (1) .. Near (2),
                                  Above (1) .. Near (3)) :=
        [others => [others => 1.0]];
      Capacity : constant Coeff_Vector (Above (1) .. Near (3)) :=
        [others => 1.0];
      Model    : Mixed_Problem (Near (6), Near (5));
   begin
      Expect ("mip");
      if Number = 1 then
         MIP.Set_Lot_Assignment (Cost, Load, Capacity, Model);
      end if;
   end Make_Lots;

   --  No line that could take a lot
   procedure Make_No_Lines (Number : Positive) is
      pragma Unreferenced (Number);
      None     : constant Matrix (1 .. 2, 1 .. 0) :=
        [others => [others => 1.0]];
      Capacity : constant Coeff_Vector (1 .. 0) := [others => 1.0];
      Model    : Mixed_Problem (1, 2);
   begin
      Expect ("mip");
      if Above (0) = 1 then
         MIP.Set_Lot_Assignment (None, None, Capacity, Model);
      end if;
   end Make_No_Lines;

   procedure Choose_Line (Number : Positive) is
      pragma Unreferenced (Number);
   begin
      Expect ("mip");
      Check
        (MIP.Choice (3, Above (Max_Dimension / 3), Above (3))
           = Max_Dimension / 3 * 3,
         "the last line for the last lot");
   end Choose_Line;

   procedure Make_Patterns (Number : Positive) is
      pragma Unreferenced (Number);
      Pieces   : constant MIP.Length_Vector (Above (1) .. Near (N)) :=
        [others => 3];
      Patterns : MIP.Pattern_Table (Above (1) .. 5, Above (1) .. Near (N));
      Last     : Dimension;
   begin
      Expect ("mip");
      MIP.Make_Patterns (10, Pieces, 0, Patterns, Last, Is_True);
   end Make_Patterns;

   --  No pieces to cut, and a table without a row
   procedure Make_No_Patterns (Number : Positive) is
      pragma Unreferenced (Number);
      Num_Pieces : constant Natural := N * (1 - Above (0));
      Num_Rows   : constant Natural := 5 * (1 - Above (0));
      Pieces     : constant MIP.Length_Vector (1 .. Num_Pieces) :=
        [others => 3];
      Patterns   : MIP.Pattern_Table (1 .. Num_Rows, 1 .. Num_Pieces);
      Last       : Dimension;
   begin
      Expect ("mip");
      MIP.Make_Patterns (10, Pieces, 0, Patterns, Last, Is_True);
   end Make_No_Patterns;

   procedure Cut_Stock (Number : Positive) is
      Patterns : constant MIP.Pattern_Table (Above (1) .. 3,
                                             Above (1) .. Near (N)) :=
        [others => [others => 2]];
      Demand   : constant MIP.Count_Vector (Above (1) .. Near (N)) :=
        [others => 3];
      Model    : Mixed_Problem (Above (3), Near (N));
   begin
      Expect ("mip");
      if Number = 1 then
         MIP.Set_Cutting_Stock (Patterns, Demand, Model);
      end if;
   end Cut_Stock;

   procedure Use_Pattern (Number : Positive) is
      pragma Unreferenced (Number);
      Patterns : constant MIP.Pattern_Table (1 .. 3, Above (1) .. Near (N)) :=
        [others => [others => 2]];
      Demand   : constant MIP.Count_Vector (Above (1) .. Near (N)) :=
        [others => 3];
   begin
      Expect ("mip");
      Check
        (MIP.Most_Uses (Patterns, Demand, Above (3)) = 2,
         "two patterns of two pieces give three");
   end Use_Pattern;

   procedure Assign (Number : Positive) is
      pragma Unreferenced (Number);
      Cost   : constant Cost_Matrix (Above (1) .. Near (2),
                                     Above (1) .. Near (3)) :=
        [others => [others => 1]];
      Work   : Flow.Assignment_Workspace (Near (3));
      Answer : Assignment (Near (2), Near (3));
   begin
      Expect ("flow");
      Flow.Solve_Assignment (Cost, Work, Answer);
   end Assign;

   --  More rows than columns
   procedure Assign_Too_Many (Number : Positive) is
      pragma Unreferenced (Number);
      Rows   : constant Positive := Above (2);
      Cost   : constant Cost_Matrix (1 .. Rows, 1 .. 2) :=
        [others => [others => 1]];
      Work   : Flow.Assignment_Workspace (2);
      Answer : Assignment (Rows, 2);
   begin
      Expect ("flow");
      Flow.Solve_Assignment (Cost, Work, Answer);
   end Assign_Too_Many;

   procedure Solve_Flow (Number : Positive) is
      Net    : Network (N, M);
      Work   : Flow.Flow_Workspace (Near (N), Near (M));
      Answer : Flow_Solution (Near (N), Near (M));
   begin
      Expect ("flow");
      case Number is
         when 1      => Flow.Solve (Net, Work, Answer);
         when 2      => Flow.Continue (Net, Work, Answer);
         when others => Flow.Verify (Net, Answer, Work, Is_True);
      end case;
   end Solve_Flow;

   procedure Find_Route (Number : Positive) is
   begin
      Expect ("flow");
      if Number = 1 then
         Check
           (Flow.Num_Arcs (1024, Above (1023)) = 1024 * 1024,
            "the arcs of the largest transportation");
      else
         Check
           (Flow.Route (2, 3, Above (2), Above (4)) = 8,
            "the last arc of a transportation");
      end if;
   end Find_Route;

   procedure Transport (Number : Positive) is
      Cost   : constant Cost_Matrix (Above (1) .. Near (2),
                                     Above (1) .. Near (3)) :=
        [others => [others => 1]];
      Supply : constant Flow_Vector (Above (1) .. Near (2)) := [others => 1];
      Demand : constant Flow_Vector (Above (1) .. Near (3)) := [others => 0];
   begin
      Expect ("flow");
      if Number = 1 then
         declare
            Net : Network (Near (6), Near (8));
         begin
            Flow.Set_Transportation (Cost, Supply, Demand, Net, Is_True);
         end;
      else
         declare
            Net : Network (6, 8);
            I   : constant Positive := Above (2);
            J   : constant Positive := Above (4);
            A   : constant Positive := Above (8);
         begin
            pragma Assert
              (not Flow.Is_Route (Cost, Supply, Demand, Net, I, J, A));
         end;
      end if;
   end Transport;

   --  More sources or destinations than a network has room for, each time
   --  that Above asks for a change
   procedure Transport_Much (Number : Positive) is
      pragma Unreferenced (Number);

      procedure Transport (Num_Sources, Num_Destinations : Natural) is
         type Costs is access Cost_Matrix;
         type Amounts is access Flow_Vector;
         type Networks is access Network;
         Cost   : constant Costs :=
           new Cost_Matrix (1 .. Num_Sources, 1 .. Num_Destinations);
         Supply : constant Amounts := new Flow_Vector (1 .. Num_Sources);
         Demand : constant Amounts := new Flow_Vector (1 .. Num_Destinations);
         Net    : constant Networks :=
           new Network
             (Natural'Min
                (Num_Sources + Num_Destinations + 1, Max_Dimension), 1);
      begin
         Cost.all := [others => [others => 1]];
         Supply.all := [others => 1];
         Demand.all := [others => 0];
         Flow.Set_Transportation
           (Cost.all, Supply.all, Demand.all, Net.all, Is_True);
      end Transport;
   begin
      Expect ("flow");
      if Above (0) = 1 then
         Transport (Max_Dimension / 2 + 1, 1);
      elsif Above (0) = 1 then
         Transport (1, Max_Dimension / 2);
      elsif Above (0) = 1 then
         Transport (Max_Dimension + 1, 0);
      elsif Above (0) = 1 then
         Transport (0, Max_Dimension + 1);
      end if;
   end Transport_Much;

   procedure Read_Sparse (Number : Positive) is
      S : Sparse_Matrix (2, 3, 1);
      A : Matrix (Above (1) .. Near (2), Above (1) .. Near (3)) :=
        [others => [others => 0.0]];
   begin
      Expect ("sparse");
      S.Col_End := [0, 1, Above (1), 1];
      S.Value := [5.0];
      if Number = 1 then
         Sparse.Unpack (S, A);
      else
         pragma Assert (Sparse.Is_Same_Column (S, A, Above (3)));
      end if;
   end Read_Sparse;

   procedure Read_Column (Number : Positive) is
      S : Sparse_Matrix (2, 3, 0);
      J : constant Positive := Above (3);
   begin
      Expect ("sparse");
      if Number = 1 then
         Is_True := Sparse.Is_In_Column (S, 1, J);
      else
         pragma Assert (not Sparse.Has_Entry (S, 1, J));
      end if;
   end Read_Column;

   --  The specification of the assignments
   procedure Define_Assignment (Number : Positive) is
      Last      : constant Positive := Above (2);
      Cost      : constant Cost_Matrix (Above (1) .. 2,
                                        Above (1) .. Near (3)) :=
        [others => [others => 0]];
      Row_Price : constant Price_Vector (Above (1) .. 2) := [others => 0];
      Col_Price : constant Price_Vector (Above (1) .. Near (3)) :=
        [others => 0];
   begin
      Expect ("spec-flow");
      if Number = 1 then
         pragma Assert
           (Spec.Flow.Never_Exceed (Cost, Row_Price, Col_Price, Last));
      else
         declare
            Col_Of : constant Match_Vector (Above (1) .. 2) := [others => 3];
         begin
            pragma Assert
              (Spec.Flow.Are_Paid
                 (Cost, Col_Of, Row_Price, Col_Price, Last));
         end;
      end if;
   end Define_Assignment;

   procedure Define_Matching (Number : Positive) is
      use type Spec.Flow.Integer_Value;
      Last   : constant Positive := Above (2);
      Col_Of : constant Match_Vector (Above (1) .. 2) := [others => 2];
   begin
      Expect ("spec-flow");
      if Number = 1 then
         declare
            Row_Of : constant Match_Vector (Above (1) .. 3) := [others => 0];
         begin
            pragma Assert (not Spec.Flow.Are_Matched (Col_Of, Row_Of, Last));
         end;
      else
         declare
            Cost : constant Cost_Matrix (Above (1) .. 2, Above (1) .. 2) :=
              [others => [others => 0]];
         begin
            pragma Assert
              (Spec.Flow.Assignment_Cost (Cost, Col_Of, Last) = 0);
         end;
      end if;
   end Define_Matching;

   procedure Define_Free (Number : Positive) is
      pragma Unreferenced (Number);
      Row_Of    : constant Match_Vector (Above (1) .. Near (3)) :=
        [others => 0];
      Col_Price : constant Price_Vector (Above (1) .. Near (3)) :=
        [others => 0];
   begin
      Expect ("spec-flow");
      pragma Assert (Spec.Flow.Free_At_Zero (Row_Of, Col_Price));
   end Define_Free;

   procedure Define_Least (Number : Positive) is
      Net    : Network (N, M);
      Cost   : constant Cost_Matrix (1 .. N, 1 .. M) :=
        [others => [others => 0]];
      Answer : Flow_Solution (Near (N), Near (M));
      Match  : Assignment (Answer.Num_Nodes, Answer.Num_Arcs);
   begin
      Expect ("spec-flow");
      if Number = 1 then
         pragma Assert (Spec.Flow.Proves_Least_Flow (Net, Answer));
      else
         pragma Assert (not Spec.Flow.Proves_Least (Cost, Match));
      end if;
   end Define_Least;

   --  The specification of the flows
   procedure Define_Flow (Number : Positive) is
      use type Spec.Flow.Integer_Value;
      Net  : Network (N, M);
      Flow : constant Flow_Vector (Above (1) .. Near (M)) := [others => 0];
   begin
      Expect ("spec-flow");
      case Number is
         when 1      =>
            pragma Assert
              (Spec.Flow.Net_Flow (Net, Flow, 1, Above (M)) = 0);
         when 2      =>
            pragma Assert (Spec.Flow.Flow_Cost (Net, Flow, Above (M)) = 0);
         when others =>
            declare
               Potential : constant Potential_Vector (Above (1) .. Near (N))
                 := [others => 0];
            begin
               pragma Assert
                 (Spec.Flow.Are_Complementary (Net, Flow, Potential));
            end;
      end case;
   end Define_Flow;

   procedure Define_Price (Number : Positive) is
      pragma Unreferenced (Number);
      Net       : Network (N, M);
      Potential : constant Potential_Vector (Above (1) .. Near (N)) :=
        [others => 0];
   begin
      Expect ("spec-flow");
      pragma Assert
        (Spec.Flow.Reduced_Cost (Net, Potential, Above (M)) = 0);
   end Define_Price;

   procedure Define_Cut (Number : Positive) is
      use type Spec.Flow.Integer_Value;
      Net : Network (N, M);
      Cut : constant Node_Set (Above (1) .. Near (N)) := [others => True];
   begin
      Expect ("spec-flow");
      case Number is
         when 1      =>
            pragma Assert (Spec.Flow.Cut_Supply (Net, Cut, Above (N)) = 0);
         when 2      =>
            pragma Assert
              (Spec.Flow.Cut_Capacity (Net, Cut, True, Above (M)) = 0);
         when others =>
            pragma Assert (not Spec.Flow.Proves_No_Flow (Net, Cut));
      end case;
   end Define_Cut;

   procedure Test_Refusals is
      --  The last call of these is that of a ghost function, which only the
      --  build that checks every contract runs.
      Both : constant Positive := (if Checks_Contracts then 2 else 1);
   begin
      Refuse_Others (With_Point'Access, 8, "a point");
      Refuse_Others (With_Row'Access, 1, "a point and a row");
      Refuse_Others (Choose_Row'Access, 2, "a row");
      Refuse_Others (With_Ray'Access, 2, "a point and a ray");
      Refuse_Others (With_Multipliers'Access, 2, "multipliers");
      Refuse_Others (With_Both'Access, 1, "a point and multipliers");
      Refuse_Others (With_Answer'Access, 8, "an answer");
      Refuse_Others (Solve_LP'Access, 3, "an LP");
      Refuse_Others (Solve_QP'Access, 3, "a QP");
      Refuse_Others (Solve_MIP'Access, 2, "a MIP");
      Refuse_Others (Check_MIP'Access, 1, "an answer for a MIP");
      Refuse_Others (Make_Knapsack'Access, 1, "a knapsack");
      Refuse_Others (Make_Lots'Access, 1, "lots");
      Refuse_Others (Make_No_Lines'Access, 1, "no lines");
      Refuse_Others (Choose_Line'Access, 1, "a line for a lot");
      Refuse_Others (Make_Patterns'Access, 1, "patterns");
      Refuse_Others (Make_No_Patterns'Access, 1, "no patterns");
      Refuse_Others (Cut_Stock'Access, 1, "stock");
      Refuse_Others (Use_Pattern'Access, 1, "the use of a pattern");
      Refuse_Others (Assign'Access, 1, "an assignment");
      Refuse_Others (Assign_Too_Many'Access, 1, "too many rows");
      Refuse_Others (Solve_Flow'Access, 3, "a flow");
      Refuse_Others (Find_Route'Access, 2, "a route");
      Refuse_Others (Transport'Access, Both, "a transportation");
      Refuse_Others (Transport_Much'Access, 1, "a large transportation");
      Refuse_Others (Read_Sparse'Access, Both, "a sparse matrix");
      Refuse_Others (Read_Column'Access, Both, "a column");

      if Checks_Contracts then
         Refuse_Others (Define_Assignment'Access, 2, "prices of a matching");
         Refuse_Others (Define_Matching'Access, 2, "a matching");
         Refuse_Others (Define_Free'Access, 1, "free columns");
         Refuse_Others (Define_Least'Access, 2, "the least cost");
         Refuse_Others (Define_Flow'Access, 3, "arcs");
         Refuse_Others (Define_Price'Access, 1, "the price of an arc");
         Refuse_Others (Define_Cut'Access, 3, "a cut");
      end if;
   end Test_Refusals;

   -----------------------------------
   -- What the small functions mean --
   -----------------------------------

   --  An answer starts as zeros, and as no answer.
   procedure Test_Defaults is
      LP_Answer  : Solution (N, M);
      MIP_Answer : Mixed_Solution (N);
      Round      : Quadratic_Problem (N, M);
      Whole      : Mixed_Problem (N, M);
      Entries    : Sparse_Matrix (N, M, 2);
      Match      : Assignment (N, M);
      Net        : Network (N, M);
      Flows      : Flow_Solution (N, M);
   begin
      Check
        (LP_Answer = (N, M, Status => Invalid_Model, Iterations => 0,
                      Objective | Dual_Bound => 0.0, X => [others => 0.0],
                      Row_Dual => [others => 0.0], Farkas => [others => 0.0],
                      Ray => [others => 0.0]),
         "an answer starts as zeros");
      Check
        (MIP_Answer = (N, Status => Invalid_Model, Nodes | Iterations => 0,
                       Objective | Dual_Bound => 0.0, X => [others => 0.0],
                       Ray => [others => 0.0]),
         "a mixed answer starts as zeros");
      Check (Round.Q = [[0.0, 0.0], [0.0, 0.0]], "Q starts as zeros");
      Check
        (Round.Linear.Cost = [0.0, 0.0]
         and then (for all A of Round.Linear.A => A = 0.0),
         "a problem starts as zeros");
      Check
        (Whole.Is_Integer = [False, False],
         "a variable is no integer unless it is said");
      Check
        (Entries.Col_End = [0, 0, 0, 0] and then Entries.Row = [1, 1]
         and then Entries.Value = [0.0, 0.0],
         "a sparse matrix starts as zeros");
      Check
        (Match = (N, M, Col_Of => [others => 0], Row_Of => [others => 0],
                  Row_Price => [others => 0], Col_Price => [others => 0],
                  Total => 0),
         "an assignment starts as zeros");
      Check
        (Net = (N, M, Supply => [others => 0], From | To => [others => 1],
                Capacity => [others => 0], Cost => [others => 0]),
         "a network starts as zeros");
      Check
        (Flows = (N, M, Status => Invalid_Model, Iterations => 0,
                  Flow => [others => 0], Potential => [others => 0],
                  Total => 0, Cut => [others => False]),
         "a flow starts as zeros");
   end Test_Defaults;

   procedure Test_Shapes is
      Model : Dense_Problem (N, M);
      Net   : Network (N, M);
   begin
      for Vars in N - 1 .. N + 1 loop
         for Rows in M - 1 .. M + 1 loop
            declare
               Answer : Solution (Vars, Rows);
               Flows  : Flow_Solution (Vars, Rows);
               Cost   : constant Cost_Matrix (1 .. N, 1 .. M) :=
                 [others => [others => 0]];
               Match  : Assignment (Vars, Rows);
            begin
               Check
                 (Same_Shape (Model, Answer) = (Vars = N and then Rows = M),
                  "the same shape of an answer");
               Check
                 (Same_Shape (Net, Flows) = (Vars = N and then Rows = M),
                  "the same shape of a flow");
               pragma Assert
                 (Spec.Flow.Same_Shape (Cost, Match)
                    = (Vars = N and then Rows = M));
            end;
         end loop;
      end loop;
      declare
         Match : Assignment (2, 3);
         Down  : constant Cost_Matrix (2 .. 3, 1 .. 3) :=
           [others => [others => 0]];
         Right : constant Cost_Matrix (1 .. 2, 2 .. 4) :=
           [others => [others => 0]];
      begin
         pragma Assert (not Spec.Flow.Same_Shape (Down, Match));
         pragma Assert (not Spec.Flow.Same_Shape (Right, Match));
      end;
   end Test_Shapes;

   --  A dense column is that of a sparse matrix only if all of its numbers
   --  are right, also those without an entry.
   procedure Test_Columns is
      S     : constant Sparse_Matrix :=
        (Num_Rows    => 2,
         Num_Cols    => 3,
         Num_Entries => 4,
         Col_End     => [0, 2, 3, 4],
         Row         => [1, 2, 1, 2],
         Value       => [5.0, 6.0, 7.0, 8.0]);
      Right : constant Matrix (1 .. 2, 1 .. 3) :=
        [[5.0, 7.0, 0.0], [6.0, 0.0, 8.0]];
      Wrong : Matrix (1 .. 2, 1 .. 3);
   begin
      for J in Right'Range (2) loop
         for I in Right'Range (1) loop
            pragma Assert
              (Sparse.Has_Entry (S, I, J) = (Right (I, J) /= 0.0));
            Wrong := Right;
            Wrong (I, J) := 9.0;
            for C in Right'Range (2) loop
               pragma Assert (Sparse.Is_Same_Column (S, Right, C));
               pragma Assert
                 (Sparse.Is_Same_Column (S, Wrong, C) = (C /= J));
            end loop;
         end loop;
      end loop;
   end Test_Columns;

   --  Which networks for a transportation have room for their arcs
   procedure Test_Transportation_Sizes is
      Half : constant := Max_Dimension / 2;
   begin
      Check (Flow.Is_Size (1, 1), "a transportation from 1 to 1");
      Check (Flow.Is_Size (1, Half - 1), "a transportation to many");
      Check (not Flow.Is_Size (1, Half), "a transportation to too many");
      Check (Flow.Is_Size (Half, 1), "a transportation from many");
      Check (not Flow.Is_Size (Half + 1, 1), "a transportation from too many");
      Check (Flow.Is_Size (1024, 1023), "the largest transportation");
      Check (not Flow.Is_Size (1024, 1024), "too large a transportation");
      Check (not Flow.Is_Size (0, 1), "a transportation from nowhere");
      Check (not Flow.Is_Size (1, 0), "a transportation to nowhere");
   end Test_Transportation_Sizes;

   procedure Test_Whole_Numbers is
      Model : Mixed_Problem (2, 0);
   begin
      Model.Is_Integer := [True, False];
      Model.Linear.Lower := [-2.0, -2.0];
      Model.Linear.Upper := [2.0, 2.0];
      Check (Has_Whole_Numbers (Model, [2.0, 0.5]), "a whole number");
      Check (Has_Whole_Numbers (Model, [-2.0, 9.0]), "a whole lower bound");
      Check (not Has_Whole_Numbers (Model, [0.5, 0.0]), "a fraction");
      Check (not Has_Whole_Numbers (Model, [3.0, 0.0]), "beyond the bounds");
      Check (not Has_Whole_Numbers (Model, [-3.0, 0.0]), "below the bounds");
      Check (not Has_Whole_Numbers (Model, [2.5, 0.0]),
             "a fraction beyond the bounds");
   end Test_Whole_Numbers;

   --  Which answers count as proved. Maximize X1 + X2 with X1 + X2 <= 3,
   --  both from 0 to 2, and X1 a whole number.
   procedure Test_Proved is
      Tolerance : constant Tolerances := Default_Tolerances;
      Model     : Mixed_Problem (2, 1);
      Round     : Quadratic_Problem (2, 1);
      Work      : MIP.Workspace (2, 1, 3);
      Answer    : Mixed_Solution (2);

      --  Answer with one part of it changed
      function Is_Proved_With
        (Status : Solve_Status; X1, Objective, Bound : Finite_Float)
         return Boolean
      is
        (MIP.Is_Proved
           (Model,
            (Answer with delta
               Status => Status, X => [X1, 3.0 - X1], Objective => Objective,
               Dual_Bound => Bound),
            Tolerance));
   begin
      Model.Is_Integer := [True, False];
      Model.Linear.Sense := Maximize;
      Model.Linear.Cost := [1.0, 1.0];
      Model.Linear.Upper := [2.0, 2.0];
      Model.Linear.A := [[1.0, 1.0]];
      Model.Linear.Row_Max := [3.0];
      MIP.Solve (Model, Work, Answer);
      Check (Answer.Status = Optimal_Verified, "a small MIP");
      for Status in Solve_Status loop
         Check
           (Is_Proved_With (Status, 1.0, 3.0, 3.0)
              = (Status in Optimal_Verified | Feasible_Suboptimal
                         | Infeasible_Verified | Iteration_Limit
                         | Numerical_Difficulties),
            "the answer of a small MIP as " & Status'Image);
         Check
           (Is_Proved_With (Status, 1.0, 3.0, 4.0)
              = (Status in Feasible_Suboptimal | Infeasible_Verified
                         | Iteration_Limit | Numerical_Difficulties),
            "a bound that is far away as " & Status'Image);
         Check
           (Is_Proved_With (Status, 1.0, 2.0, 2.0)
              = (Status in Infeasible_Verified | Iteration_Limit
                         | Numerical_Difficulties),
            "a wrong objective value as " & Status'Image);
         Check
           (Is_Proved_With (Status, 1.5, 3.0, 3.0)
              = (Status in Infeasible_Verified | Iteration_Limit
                         | Numerical_Difficulties),
            "a fraction as " & Status'Image);
         Check
           (Is_Proved_With (Status, 0.0, 3.0, 3.0)
              = (Status in Infeasible_Verified | Iteration_Limit
                         | Numerical_Difficulties),
            "a point outside as " & Status'Image);

         --  Zeros prove nothing but that the problem of zeros has them.
         declare
            Zeros : constant Solution (2, 1) :=
              (2, 1, Status => Status, others => <>);
         begin
            Check
              (LP.Is_Proved (Model.Linear, Zeros, Tolerance)
                 = (Status in Iteration_Limit | Numerical_Difficulties),
               "zeros for an LP as " & Status'Image);
            Check
              (QP.Is_Proved (Round, Zeros, Tolerance)
                 = (Status in Optimal_Verified | Iteration_Limit
                            | Numerical_Difficulties),
               "zeros for a QP as " & Status'Image);
         end;
      end loop;

      --  A linear program that a limit has ended: a point and its value, but
      --  no bound for the others
      declare
         Part : Solution (2, 1) :=
           (2, 1, Status => Feasible_Suboptimal, X => [1.0, 1.5],
            Objective => 2.5, Dual_Bound => Unknown_Bound (Maximize),
            others => <>);
      begin
         Check (LP.Is_Proved (Model.Linear, Part, Tolerance),
                "a feasible point of an LP");
         Part.Objective := 3.0;
         Check (not LP.Is_Proved (Model.Linear, Part, Tolerance),
                "a feasible point of an LP with another value");
         Part.Objective := 2.5;
         Part.Dual_Bound := 3.0;
         Check (not LP.Is_Proved (Model.Linear, Part, Tolerance),
                "a bound without a proof");
         Part.Dual_Bound := Unknown_Bound (Maximize);
         Part.X := [2.5, 0.0];
         Check (not LP.Is_Proved (Model.Linear, Part, Tolerance),
                "a point outside of an LP");

         --  (2 + X1) ** 2 / 2 is 4.5 at 1, but for the 2 that are constant.
         Round.Q := [[1.0, 0.0], [0.0, 0.0]];
         Round.Linear.Cost := [2.0, 0.0];
         Part.X := [1.0, 0.0];
         Part.Objective := 2.5;
         Part.Dual_Bound := Unknown_Bound (Minimize);
         Check (QP.Is_Proved (Round, Part, Tolerance),
                "a feasible point of a QP");
         Part.Objective := 2.0;
         Check (not QP.Is_Proved (Round, Part, Tolerance),
                "a feasible point of a QP with another value");
         Part.Objective := 2.5;
         Part.Dual_Bound := 0.0;
         Check (not QP.Is_Proved (Round, Part, Tolerance),
                "a bound of a QP without a proof");
         Part.Dual_Bound := Unknown_Bound (Minimize);
         Part.X := [-1.0, 0.0];
         Part.Objective := -1.5;
         Check (not QP.Is_Proved (Round, Part, Tolerance),
                "a point outside of a QP");
      end;

      --  X2 has no end any more, and X1 still is a whole number.
      Model.Linear.Upper (2) := Infinity_Bound;
      Model.Linear.Row_Max := [Infinity_Bound];
      Answer.Status := Unbounded_Verified;
      Answer.Ray := [0.0, 1.0];
      Answer.X := [1.0, 0.0];
      Check (MIP.Is_Proved (Model, Answer, Tolerance), "a way without an end");
      Answer.X := [1.5, 0.0];
      Check (not MIP.Is_Proved (Model, Answer, Tolerance),
             "a way without an end that starts at a fraction");
   end Test_Proved;

   --  The objective has to be that of the point, and close to the bound, on
   --  both sides. Of a feasible point, the other conditions say half of this.
   --  One that is outside by less than the tolerance shows the rest. Minimize
   --  1.0E9 * X with X >= 1.
   procedure Test_Sides is
      Tolerance : constant Tolerances := Default_Tolerances;
      Model     : Quadratic_Problem (1, 0);

      procedure Try
        (Objective : Finite_Float; Is_Right : Boolean; Name : String)
      is
         Answer : constant Solution (1, 0) :=
           (1, 0, Status => Optimal_Verified, X => [1.0 - 0.9E-7],
            Objective => Objective, Dual_Bound => 1.0E9 - 1.0,
            others => <>);
         In_LP  : constant Boolean :=
           LP.Is_Proved (Model.Linear, Answer, Tolerance);
         In_QP  : constant Boolean := QP.Is_Proved (Model, Answer, Tolerance);
      begin
         Check (In_QP = Is_Right, Name & " of a QP");
         pragma Assert
           (Spec.Proves_Optimal (Model, Answer, Tolerance) = Is_Right);

         --  A quadratic program is never one to maximize.
         if Model.Linear.Sense = Minimize then
            Check (In_LP = Is_Right, Name & " of an LP");
            pragma Assert
              (Spec.Proves_Optimal (Model.Linear, Answer, Tolerance)
                 = Is_Right);
         end if;
      end Try;
   begin
      Model.Linear.Cost := [1.0E9];
      Model.Linear.Lower := [1.0];
      Try (1.0E9 - 90.0, True, "the value");
      Try (1.0E9 + 50.0, False, "more than the value");
      Try (1.0E9 - 150.0, False, "less than the bound");
      Model.Linear.Sense := Maximize;
      Try (1.0E9 - 90.0, False, "the largest value");

      Model.Linear.Cost := [-1.0];
      for Sense in Objective_Sense loop
         Model.Linear.Sense := Sense;
         declare
            Answer : constant Solution (1, 0) :=
              (1, 0, Status => Unbounded_Verified, X => [1.0], Ray => [1.0],
               others => <>);
         begin
            Check
              (QP.Is_Proved (Model, Answer, Tolerance) = (Sense = Minimize),
               "a way without an end, " & Sense'Image);
            pragma Assert
              (Spec.Proves_Unbounded
                 (Model, Answer.X, Answer.Ray, Tolerance)
                 = (Sense = Minimize));
         end;
      end loop;
   end Test_Sides;

   --  What counts as a solution of a mixed-integer program. That an answer is
   --  the best of them all is something to prove, not to run.
   procedure Test_Solutions is
      use Spec.Mixed;
      Model : Mixed_Problem (2, 1);
   begin
      --  X1 + X2 <= 3.5, where X1 is a whole number from 1 to 3
      Model.Is_Integer := [True, False];
      Model.Linear.Lower := [1.0, 0.0];
      Model.Linear.Upper := [3.0, Infinity_Bound];
      Model.Linear.A := [[1.0, 1.0]];
      Model.Linear.Row_Max := [3.5];
      pragma Assert
        (Is_Solution (Model, (2, X => [3.0, 0.5], Whole => [3, 0])));
      pragma Assert
        (not Is_Solution (Model, (2, X => [3.0, 0.5], Whole => [2, 0])));
      pragma Assert
        (not Is_Solution (Model, (2, X => [2.5, 0.5], Whole => [2, 0])));
      pragma Assert
        (not Is_Solution (Model, (2, X => [3.0, 0.5001], Whole => [3, 0])));
      pragma Assert
        (not Is_Solution (Model, (2, X => [0.0, 0.5], Whole => [0, 0])));
      pragma Assert
        (not Is_Solution (Model, (1, X => [3.0], Whole => [3])));
   end Test_Solutions;

   procedure Test_Matchings is
      use Spec.Flow;
   begin
      pragma Assert (Is_Assignment ([2, 1], 2));
      pragma Assert (not Is_Assignment ([2, 2], 2));
      pragma Assert (not Is_Assignment ([0, 1], 2));
      pragma Assert (not Is_Assignment ([3, 1], 2));

      pragma Assert (Are_Matched ([2, 1], [2, 1, 0], 2));
      pragma Assert (not Are_Matched ([2, 1], [2, 1, 1], 2));
      pragma Assert (not Are_Matched ([2, 1], [2, 0, 0], 2));
      pragma Assert (not Are_Matched ([2, 4], [0, 1, 0], 2));
      pragma Assert (not Are_Matched ([2, 1], [2, 1, 0], 1));

      pragma Assert (Free_At_Zero ([0, 1], [0, -1]));
      pragma Assert (not Free_At_Zero ([0, 1], [-1, -1]));
      pragma Assert (not Free_At_Zero ([0, 1], [0, 1]));

      --  Row 1 pays its way to column 2, and row 2 to column 1.
      pragma Assert (Never_Exceed ([[5, 3], [1, 2]], [3, 1], [0, 0], 2));
      pragma Assert (not Never_Exceed ([[5, 3], [1, 2]], [3, 2], [0, 0], 2));
      pragma Assert (Are_Paid ([[5, 3], [1, 2]], [2, 1], [3, 1], [0, 0], 2));
      pragma Assert
        (not Are_Paid ([[5, 3], [1, 2]], [2, 1], [3, 0], [0, 0], 2));
      pragma Assert
        (not Are_Paid ([[5, 3], [1, 2]], [2, 0], [3, 1], [0, 0], 2));
   end Test_Matchings;

   procedure Test_Networks is
      use Spec.Flow;
      Net : Network (2, 1);
   begin
      --  Five units from node 1 to node 2
      Net.Supply := [5, -5];
      Net.To := [2];
      Net.Capacity := [9];
      pragma Assert (Is_Flow (Net, [5]));
      pragma Assert (not Is_Flow (Net, [4]));
      pragma Assert (not Is_Flow (Net, [5, 0]));
      for First in 1 .. 2 loop
         declare
            Empty : constant Network (0, 1) := (0, 1, others => <>);
            Flows : constant Flow_Vector (First .. First) := [others => 0];
         begin
            pragma Assert (Is_Flow (Empty, Flows) = (First = 1));
         end;
      end loop;

      --  Neither node alone shows that there is no flow, unless the arc is
      --  too small.
      for Capacity in Flow_Value range 4 .. 6 loop
         Net.Capacity := [Capacity];
         pragma Assert (Proves_No_Flow (Net, [True, False]) = (Capacity < 5));
         pragma Assert (Proves_No_Flow (Net, [False, True]) = (Capacity < 5));
         pragma Assert (not Proves_No_Flow (Net, [False, False]));
         pragma Assert (not Proves_No_Flow (Net, [True, True]));
      end loop;
   end Test_Networks;

   procedure Run is
   begin
      Test_Refusals;
      Test_Defaults;
      Test_Shapes;
      Test_Columns;
      Test_Transportation_Sizes;
      Test_Whole_Numbers;
      Test_Proved;
      Test_Sides;
      Test_Solutions;
      Test_Matchings;
      Test_Networks;
      Report ("contracts");
   end Run;

end Contract_Tests;
