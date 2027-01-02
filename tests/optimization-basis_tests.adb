pragma Ada_2022;

with Optimization.Basis;
with Optimization.Tableau;
with Optimization.Types;
with Test_Support;

package body Optimization.Basis_Tests is
   use Optimization.Basis;
   use Optimization.Tableau;
   use Optimization.Types;
   use Test_Support;

   --  A problem, of which only A matters, its basis and the factors of this
   type Test_Case (N, M : Index) is record
      Model     : Dense_Problem (N, M);
      F         : Factors (N, M);
      Col_Place : Place_Vector (1 .. N) := [others => At_Lower];
      Row_Place : Place_Vector (1 .. M) := [others => At_Lower];
      B_Var     : Variable_Vector (1 .. M) := [others => 1];
   end record;

   --  A whole number from -9.0 to 9.0, but not zero
   function Digit return Coeff_Float is
      Value : constant Positive := Int (1, 18);
   begin
      return Coeff_Float (if Value > 9 then Value - 19 else Value);
   end Digit;

   function Place_Of (C : Test_Case; V : Variable) return Place is
     (if V > C.N then C.Row_Place (V - C.N) else C.Col_Place (V));

   procedure Put (C : in out Test_Case; V : Variable; Where : Place) is
   begin
      if V > C.N then
         C.Row_Place (V - C.N) := Where;
      else
         C.Col_Place (V) := Where;
      end if;
   end Put;

   --  The column of the variable V in the scaled equations
   function Column (C : Test_Case; V : Variable) return Number_Vector is
      Y : Number_Vector (1 .. C.M) := [others => 0.0];
   begin
      if V > C.N then
         Y (V - C.N) := 1.0;
      else
         for I in Y'Range loop
            Y (I) := C.Model.A (I, V) * C.F.Col_Scale (V) * C.F.Row_Scale (I);
         end loop;
      end if;
      return Y;
   end Column;

   --  Whether the sum of the products of X and Y is Value, but for rounding
   --  errors
   function Is_Product (X, Y : Number_Vector; Value : Number) return Boolean
   is
      Sum   : Long_Float := 0.0;
      Sizes : Long_Float := 1.0 + abs Value;
   begin
      for I in X'Range loop
         Sum := Sum + X (I) * Y (I);
         Sizes := Sizes + abs (X (I) * Y (I));
      end loop;
      return abs (Sum - Value) <= 1.0E-9 * Sizes;
   end Is_Product;

   --  How many entries the factors have but for the pivots
   function Entries_Of (F : Factors) return Natural is
      Count : Natural := 0;
   begin
      for K in 1 .. F.Num_Pivots loop
         Count := Count + F.Line_End (K);
      end loop;
      return Count;
   end Entries_Of;

   --  Row R of the columns in the basis
   function Row_Of_Basis (C : Test_Case; R : Index) return Number_Vector is
      Line : Number_Vector (1 .. C.M);
   begin
      for K in Line'Range loop
         Line (K) := Column (C, C.B_Var (K)) (R);
      end loop;
      return Line;
   end Row_Of_Basis;

   function Random_Side (M : Index) return Number_Vector is
      Y : Number_Vector (1 .. M);
   begin
      for I in Y'Range loop
         Y (I) := (if Chance (50) then Digit else 0.0);
      end loop;
      return Y;
   end Random_Side;

   --  Puts solutions of both kinds of equations into them.
   procedure Check_Solutions (C : Test_Case; Name : String) is
      Y : constant Number_Vector := Random_Side (C.M);
      Z : Number_Vector := Y;
   begin
      Solve (C.F, Z);
      Check ((for all R in Y'Range =>
                Is_Product (Row_Of_Basis (C, R), Z, Y (R))),
             Name & ": a wrong solution");
      Z := Y;
      Solve_Transposed (C.F, Z);
      Check ((for all R in Y'Range =>
                Is_Product (Column (C, C.B_Var (R)), Z, Y (R))),
             Name & ": a wrong solution of the transposed equations");
   end Check_Solutions;

   --  Everything that Factorize promises. No entry of the factors is zero,
   --  and no multiple of a row is so large that it makes rounding errors grow.
   procedure Check_Factors
     (C : Test_Case; Old_Cols, Old_Rows : Place_Vector; Name : String)
   is
      Count : Natural := 0;
      Z     : Number_Vector (1 .. C.M);
   begin
      for V in 1 .. C.N + C.M loop
         if Place_Of (C, V) = Basic then
            Count := Count + 1;
         end if;
      end loop;
      Check (Count = C.M
             and then
               (for all R in 1 .. C.M =>
                  Place_Of (C, C.B_Var (R)) = Basic
                  and then (for all K in 1 .. R - 1 =>
                              C.B_Var (K) /= C.B_Var (R))),
             Name & ": a basis that is none");
      Check ((for all K in 1 .. C.F.Num_Pivots =>
                (for all E in 1 .. C.F.Line_End (K) =>
                   C.F.Line_Value (K, E) /= 0.0)),
             Name & ": a zero among the entries");
      Check ((for all K in 1 .. C.F.Num_Pivots =>
                (for all E in 1 .. C.F.Low_End (K) =>
                   abs C.F.Line_Value (K, E) <= 10.0 + 1.0E-9)),
             Name & ": a multiple that is too large");

      --  What has left depends on what has stayed: it needs none of the
      --  slacks that have come.
      for J in 1 .. C.N loop
         if Old_Cols (J) = Basic and then C.Col_Place (J) /= Basic then
            Z := Column (C, J);
            Solve (C.F, Z);
            Check ((for all R in Z'Range =>
                      abs Z (R) <= 1.0E-6
                      or else C.B_Var (R) <= C.N
                      or else Old_Rows (C.B_Var (R) - C.N) = Basic),
                   Name & ": column" & J'Image & " should have stayed");
         end if;
      end loop;
   end Check_Factors;

   --  V comes into the basis at the largest entry of its column, if that is
   --  not too small.
   procedure Exchange (C : in out Test_Case; V : Variable; Name : String) is
      Y    : Number_Vector := Column (C, V);
      Z    : Number_Vector := Y;
      Line : Number_Vector (1 .. C.M);
      R    : Index := 1;
   begin
      Solve (C.F, Z);
      Solve_Entering (C.F, Y);
      Check (Y = Z, Name & ": another solution for a column that enters");
      for I in Y'Range loop
         if abs Y (I) > abs Y (R) then
            R := I;
         end if;
      end loop;
      if abs Y (R) >= 0.01 then
         Solve_Row (C.F, R, Line);
         Check ((for all K in Line'Range =>
                   Is_Product (Column (C, C.B_Var (K)), Line,
                               (if K = R then 1.0 else 0.0))),
                Name & ": a wrong row of the inverse");
         Update (C.F, R, Y (R));
         Put (C, C.B_Var (R), At_Lower);
         Put (C, V, Basic);
         C.B_Var (R) := V;
      end if;
   end Exchange;

   --  Any matrix, and a basis of any of its columns
   procedure Set_Any (C : in out Test_Case; Name : String) is
      Density  : constant Natural := Int (10, 70);
      Left     : Dimension := C.M;
      Old_Cols : Place_Vector (1 .. C.N);
      Old_Rows : Place_Vector (1 .. C.M);
   begin
      for J in 1 .. C.N loop
         C.F.Col_Scale (J) := 2.0 ** Int (-3, 3);
         for I in 1 .. C.M loop
            C.Model.A (I, J) := (if Chance (Density) then Digit else 0.0);
         end loop;
         if Left > 0 and then Chance (70) then
            C.Col_Place (J) := Basic;
            Left := Left - 1;
         end if;
      end loop;
      for I in 1 .. C.M loop
         C.F.Row_Scale (I) := 2.0 ** Int (-3, 3);
         if Left > 0 then
            C.Row_Place (I) := Basic;
            Left := Left - 1;
         end if;
      end loop;
      Old_Cols := C.Col_Place;
      Old_Rows := C.Row_Place;
      Load (C.Model, C.F);
      Load_Values (C.Model, C.F);
      Factorize (C.Model, C.F, C.Col_Place, C.Row_Place, C.B_Var);
      Check_Factors (C, Old_Cols, Old_Rows, Name);
      Check_Solutions (C, Name);
   end Set_Any;

   --  Exchanges of some columns
   procedure Try_Any (Number : Positive) is
   begin
      Seed (Number);
      declare
         Name : constant String := "basis" & Number'Image;
         C    : Test_Case (N => Int (1, 12), M => Int (1, 10));
         V    : Variable;
      begin
         Set_Any (C, Name);
         for Count in 1 .. Int (1, 6) loop
            V := Int (1, C.N + C.M);
            if Place_Of (C, V) /= Basic then
               Exchange (C, V, Name);
               Check_Solutions (C, Name & "," & Count'Image & " exchanges");
            end if;
         end loop;
      end;
   end Try_Any;

   --  As many exchanges as there is room for. After that, nothing changes.
   procedure Test_Full is
      C      : Test_Case (N => 12, M => 8);
      Before : Factors (12, 8);
      V      : Variable;
   begin
      Seed (1);
      Set_Any (C, "the full basis");
      for Count in 1 .. 1000 loop
         Before := C.F;
         V := Int (1, C.N + C.M);
         if Place_Of (C, V) /= Basic then
            Exchange (C, V, "the full basis");
            exit when Is_Full (Before);
            Check_Solutions (C, "the full basis," & Count'Image);
         end if;
      end loop;
      Check (Before.Num_Updates = Max_Updates and then C.F = Before,
             "an update of factors without room for it");
   end Test_Full;

   --  The second column is the first one and a little more, which makes them
   --  independent, or can be a rounding error.
   procedure Test_Dependent (More : Long_Float; Stays : Boolean) is
      C : Test_Case (N => 2, M => 2);
   begin
      C.Model.A := [[1.0, 1.0], [1.0, 1.0 + More]];
      C.Col_Place := [others => Basic];
      Load (C.Model, C.F);
      Load_Values (C.Model, C.F);
      Factorize (C.Model, C.F, C.Col_Place, C.Row_Place, C.B_Var);
      Check ((C.Col_Place = [Basic, Basic]) = Stays
             and then (C.Row_Place = [At_Lower, At_Lower]) = Stays,
             "columns that differ by" & More'Image);
   end Test_Dependent;

   --  The numbers from 1 to Size in any order
   function Any_Order (Size : Index) return Index_Vector is
      List  : Index_Vector (1 .. Size) := [for K in 1 .. Size => K];
      Other : Index;
      Kept  : Index;
   begin
      for K in List'Range loop
         Other := Int (K, Size);
         Kept := List (K);
         List (K) := List (Other);
         List (Other) := Kept;
      end loop;
      return List;
   end Any_Order;

   --  A basis that has, in some order, Cols columns with a single entry one
   --  after the other, then Rows rows with a single entry, and then a part
   --  without a zero, up to Size. The rows after that have their slacks in
   --  the basis, and the columns after that are not in it. In this order the
   --  factors get no entry where the basis has none.
   type Stairs is record
      Cols, Rows : Dimension;
      Size       : Index;
   end record;

   function May_Have_Entry (S : Stairs; I, J : Index) return Boolean is
     (if I > S.Size or else J > S.Size then True
      elsif I <= S.Cols then J >= I
      elsif J > S.Cols + S.Rows then I > S.Cols + S.Rows
      else J > S.Cols and then J <= I);

   procedure Set_Stairs
     (C       : in out Test_Case;
      S       : Stairs;
      Density : Natural;
      Entries : out Natural)
   is
      Row_At   : constant Index_Vector := Any_Order (C.M);
      Col_At   : constant Index_Vector := Any_Order (C.N);
      Is_Dense : Boolean;
   begin
      Entries := 0;
      for I in Row_At'Range loop
         for J in Col_At'Range loop
            Is_Dense := Integer'Min (I, J) > S.Cols + S.Rows;
            if I = J and then I <= S.Size then
               C.Model.A (Row_At (I), Col_At (J)) :=
                 (if Is_Dense then 40.0 else Digit);
            elsif May_Have_Entry (S, I, J)
              and then (Is_Dense or else Chance (Density))
            then
               C.Model.A (Row_At (I), Col_At (J)) := Digit;
               if J <= S.Size then
                  Entries := Entries + 1;
               end if;
            end if;
         end loop;
      end loop;
      for K in 1 .. S.Size loop
         C.Col_Place (Col_At (K)) := Basic;
      end loop;
      for K in S.Size + 1 .. C.M loop
         C.Row_Place (Row_At (K)) := Basic;
      end loop;
   end Set_Stairs;

   procedure Try_Stairs (Number : Positive) is
      S        : Stairs;
      Density  : Natural;
      Entries  : Natural;
      New_Cols : Natural;
      New_Rows : Natural;
   begin
      Seed (Number);
      S.Cols := Int (0, 9);
      S.Rows := Int (0, 9);
      S.Size := S.Cols + S.Rows + Int (1, 4);
      Density := Int (20, 90);
      New_Cols := Int (0, 4);
      New_Rows := Int (0, 4);
      declare
         Name : constant String := "stairs" & Number'Image;
         C    : Test_Case (N => S.Size + New_Cols, M => S.Size + New_Rows);
      begin
         Set_Stairs (C, S, Density, Entries);
         Load (C.Model, C.F);
         Load_Values (C.Model, C.F);
         Factorize (C.Model, C.F, C.Col_Place, C.Row_Place, C.B_Var);
         Check (C.F.Num_Pivots = C.M and then C.F.Num_Slacks = New_Rows,
                Name & ": a column left");
         Check (C.F.First_Low > C.F.Num_Slacks + S.Cols,
                Name & ": the columns with one entry did not come first");
         Check (Entries_Of (C.F) <= Entries,
                Name & ":" & Entries_Of (C.F)'Image
                & " entries of the factors from" & Entries'Image);

         --  The part without a zero comes last. Its rows have the same number
         --  of entries, so that the largest one of a column is its pivot.
         if S.Size > S.Cols + S.Rows + 1 then
            Check ((for all K in C.F.Num_Slacks + S.Cols + S.Rows + 1
                      .. C.F.Num_Pivots =>
                      (for all E in 1 .. C.F.Low_End (K) =>
                         abs C.F.Line_Value (K, E) <= 1.0)),
                   Name & ": a pivot that is too small");
         end if;
         Check_Solutions (C, Name);
      end;
   end Try_Stairs;

   --  The first column and the first row, in any order, have no zero, the
   --  others one entry on the diagonal as well. To take the full column first
   --  would fill everything.
   procedure Test_Arrow (Size : Index) is
      Row_At : constant Index_Vector := Any_Order (Size);
      Col_At : constant Index_Vector := Any_Order (Size);
      C      : Test_Case (Size, Size);
   begin
      for K in 1 .. Size loop
         C.Model.A (Row_At (1), Col_At (K)) := 1.0;
         C.Model.A (Row_At (K), Col_At (1)) := 1.0;
         C.Model.A (Row_At (K), Col_At (K)) := 4.0;
      end loop;
      C.Col_Place := [others => Basic];
      Load (C.Model, C.F);
      Load_Values (C.Model, C.F);
      Factorize (C.Model, C.F, C.Col_Place, C.Row_Place, C.B_Var);
      Check (Entries_Of (C.F) = 2 * (Size - 1),
             "an arrow:" & Entries_Of (C.F)'Image & " entries");
      Check_Solutions (C, "an arrow");
   end Test_Arrow;

   procedure Run is
   begin
      Test_Full;
      Test_Dependent (1.0E-9, Stays => False);
      Test_Dependent (1.0E-5, Stays => True);
      for Size in 3 .. 12 loop
         Test_Arrow (Size);
      end loop;
      for Number in 1 .. (if Checks_Contracts then 100 else 2_000) loop
         Try_Any (Number);
         Try_Stairs (Number);
      end loop;
   end Run;

end Optimization.Basis_Tests;
