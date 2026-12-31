pragma Ada_2022;

with Ada.Text_IO;
with Optimization.MIP;
with Optimization.Types;

--  Aluminium profiles of 6 m are sawn into pieces. How few of them give the
--  pieces that are needed, and what is to be cut from each?
procedure Cutting_Stock_1D is
   use Ada.Text_IO;
   use Optimization;
   use Optimization.MIP;
   use Optimization.Types;

   Stock  : constant Length := 6_000;                       --  mm
   Kerf   : constant Kerf_Width := 4;                       --  mm for each cut
   Pieces : constant Length_Vector := [2_150, 1_480, 1_120, 760];
   Demand : constant Count_Vector := [18, 25, 31, 40];

   --  All ways to cut a profile that waste less than the shortest piece
   Patterns : Pattern_Table (1 .. 100, Pieces'Range);
   Last     : Dimension;
   Is_All   : Boolean;
begin
   Make_Patterns (Stock, Pieces, Kerf, Patterns, Last, Is_All);
   Put_Line
     (Last'Image & " patterns" & (if Is_All then "" else ", but not all"));

   declare
      Model  : Mixed_Problem (Num_Vars => Last, Num_Rows => Pieces'Length);
      Work   : Workspace (Last, Pieces'Length, Max_Nodes => 100);
      Result : Mixed_Solution (Last);
      Used   : Natural;
      Needed : Natural := 0;
   begin
      Set_Cutting_Stock (Patterns, Demand, Model);
      Solve (Model, Work, Result);
      Put_Line (Result.Status'Image & " after" & Result.Nodes'Image
                & " linear programs");
      if Result.Status not in Optimal_Verified | Feasible_Suboptimal then
         return;
      end if;

      --  The numbers of profiles are whole numbers, exactly.
      for K in 1 .. Last loop
         if Result.X (K) > 0.0 then
            Used := 0;
            Put (Natural'Image (Natural (Result.X (K))) & " x");
            for P in Pieces'Range loop
               for Count in 1 .. Patterns (K, P) loop
                  Put (Pieces (P)'Image);
                  Used := Used + Pieces (P) + Kerf;
               end loop;
            end loop;
            Put_Line
              (", left over"
               & Integer'Image (Integer'Max (0, Stock - Used)) & " mm");
         end if;
      end loop;
      for P in Pieces'Range loop
         Needed := Needed + Demand (P) * Pieces (P);
      end loop;
      Put_Line ("profiles:" & Natural'Image (Natural (Result.Objective))
                & ", at least"
                & Natural'Image
                    (Natural (Long_Float'Ceiling (Result.Dual_Bound - 1.0E-6)))
                & " are needed");
      Put_Line
        ("material used:"
         & Natural'Image
             (Natural
                (100.0 * Long_Float (Needed)
                 / (Result.Objective * Long_Float (Stock)))) & " %");
   end;
end Cutting_Stock_1D;
