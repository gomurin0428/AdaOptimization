pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Tableau;
with Optimization.Types;

--  The matrix of the basis for the revised simplex method, as a product of
--  sparse factors.
--
--  The rows of a problem become equations with a slack for each, A * X + S = 0
--  in scaled numbers. The columns of the basic variables, each a column of A
--  or a unit vector, make up a square matrix B. Solve and Solve_Transposed
--  solve equations with it in about as many steps as its factors have entries.
--
--  Nothing here is proved about the solutions. What is proved is that every
--  step ends, stays within its arrays and overflows nothing, whatever the
--  memory of the caller has in it: an index from a list is held to the size
--  of the problem where it is read, since a check of all lists before would
--  take longer than most calls.
private package Optimization.Basis
  with SPARK_Mode, Always_Terminates
is
   use Optimization.Tableau;
   use Optimization.Types;

   type Index_Matrix is array (Positive range <>, Positive range <>) of Index;
   type Size_Vector is array (Positive range <>) of Dimension;
   type Step_Vector is array (Positive range <>) of Positive;

   --  How often a column of B may be exchanged before its factors are
   --  computed again
   Max_Updates : constant := 64;

   type Factors (Num_Vars : Index; Num_Rows : Dimension) is record
      --  X (J) = Col_Scale (J) * its scaled value; the scaled value of row I
      --  is Row_Scale (I) * its value.
      Col_Scale : Scale_Vector (1 .. Num_Vars) := [others => 1.0];
      Row_Scale : Scale_Vector (1 .. Num_Rows) := [others => 1.0];

      --  Where A has entries that are not zero: the rows of each column, and
      --  the columns of each row with the entries in scaled numbers
      Col_Size  : Size_Vector (1 .. Num_Vars) := [others => 0];
      Col_Row   : Index_Matrix (1 .. Num_Vars, 1 .. Num_Rows) :=
        [others => [others => 1]];
      Row_Size  : Size_Vector (1 .. Num_Rows) := [others => 0];
      Row_Col   : Index_Matrix (1 .. Num_Rows, 1 .. Num_Vars) :=
        [others => [others => 1]];
      Row_Value : Number_Matrix (1 .. Num_Rows, 1 .. Num_Vars) :=
        [others => [others => 0.0]];

      --  The factors: step K eliminates the column of the variable Order (K)
      --  with the row Pivot_Row (K). Line K has first the multiples of that
      --  row that the step takes from others, then the entries in the rows
      --  that were used before. The first Num_Slacks steps are for slacks,
      --  which have no entries elsewhere.
      Num_Pivots : Dimension := 0;
      Num_Slacks : Dimension := 0;
      First_Low  : Positive := 1;
      Order      : Variable_Vector (1 .. Num_Rows) := [others => 1];
      Pivot_Row  : Index_Vector (1 .. Num_Rows) := [others => 1];
      Pivot      : Number_Vector (1 .. Num_Rows) := [others => 1.0];
      Low_End    : Size_Vector (1 .. Num_Rows) := [others => 0];
      Line_End   : Size_Vector (1 .. Num_Rows) := [others => 0];
      Line_Row   : Index_Matrix (1 .. Num_Rows, 1 .. Num_Rows) :=
        [others => [others => 1]];
      Line_Value : Number_Matrix (1 .. Num_Rows, 1 .. Num_Rows) :=
        [others => [others => 0.0]];

      --  The same entries by rows, if there is room for them: those in row
      --  Pivot_Row (K) fill line K from its other end, first the multiples
      --  (Back_Low), then the others (up to Back_End).
      Has_Rows   : Boolean := False;
      Back_Low   : Size_Vector (1 .. Num_Rows) := [others => 0];
      Back_End   : Size_Vector (1 .. Num_Rows) := [others => 0];

      --  The updates since then, as Forrest and Tomlin make them: update K
      --  puts a new column of the upper factor in the place of that of row
      --  Update_At (K), and makes it the last one. Update_Pivot, _Row and
      --  _Value have its entries. The row still has entries in columns that
      --  now come before its own; the multiples of other rows in Eta_Row and
      --  Eta_Value take them away.
      Num_Updates  : Dimension := 0;
      Update_At    : Index_Vector (1 .. Max_Updates) := [others => 1];
      Update_Pivot : Number_Vector (1 .. Max_Updates) := [others => 1.0];
      Update_Size  : Size_Vector (1 .. Max_Updates) := [others => 0];
      Update_Row   : Index_Matrix (1 .. Max_Updates, 1 .. Num_Rows) :=
        [others => [others => 1]];
      Update_Value : Number_Matrix (1 .. Max_Updates, 1 .. Num_Rows) :=
        [others => [others => 0.0]];
      Eta_Size     : Size_Vector (1 .. Max_Updates) := [others => 0];
      Eta_Row      : Index_Matrix (1 .. Max_Updates, 1 .. Num_Rows) :=
        [others => [others => 1]];
      Eta_Value    : Number_Matrix (1 .. Max_Updates, 1 .. Num_Rows) :=
        [others => [others => 0.0]];

      --  Where the column of each row in the upper factor is now: step K
      --  above, or update K (Num_Rows + K)
      Step_At      : Step_Vector (1 .. Num_Rows) := [others => 1];

      --  Memory for the computation of the factors
      Is_Open   : Flag_Vector (1 .. Num_Rows) := [others => False];
      Is_Listed : Flag_Vector (1 .. Num_Rows) := [others => False];
      Row_Count : Size_Vector (1 .. Num_Rows) := [others => 0];
      Listed    : Index_Vector (1 .. Num_Rows) := [others => 1];
      Part      : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Waits     : Flag_Vector (1 .. Num_Vars) := [others => False];
      Col_Count : Size_Vector (1 .. Num_Vars) := [others => 0];
      Next_Col  : Index_Vector (1 .. Num_Vars) := [others => 1];
   end record;

   function Same_Size (Model : Dense_Problem; F : Factors) return Boolean is
     (F.Num_Vars = Model.Num_Vars and then F.Num_Rows = Model.Num_Rows)
   with Global => null;

   --  A row or a column from a list, and the size of a list, held to the size
   --  of the problem. For a list that was made here, this changes nothing.

   function Row_Of (F : Factors; I : Index) return Index is
     (Index'Min (I, F.Num_Rows))
   with
     Global => null,
     Pre    => F.Num_Rows > 0,
     Post   => Row_Of'Result <= F.Num_Rows;

   function Col_Of (F : Factors; J : Index) return Index is
     (Index'Min (J, F.Num_Vars))
   with
     Global => null,
     Post   => Col_Of'Result <= F.Num_Vars;

   function Row_Length (F : Factors; I : Index) return Dimension is
     (Dimension'Min (F.Row_Size (I), F.Num_Vars))
   with
     Global => null,
     Pre    => I <= F.Num_Rows,
     Post   => Row_Length'Result <= F.Num_Vars;

   function Col_Length (F : Factors; J : Index) return Dimension is
     (Dimension'Min (F.Col_Size (J), F.Num_Rows))
   with
     Global => null,
     Pre    => J <= F.Num_Vars,
     Post   => Col_Length'Result <= F.Num_Rows;

   --  A divided by a pivot, unless that is too small to divide by. None that
   --  was chosen here is.
   function Ratio (A, Pivot : Number) return Number is
     (Clamp (A / (if abs Pivot >= Pivot_Floor then Pivot else 1.0)))
   with Global => null;

   --  The entry of A in scaled numbers
   function Scaled
     (Model : Dense_Problem; F : Factors; I, J : Index) return Number
   is
     (Model.A (I, J) * F.Col_Scale (J) * F.Row_Scale (I))
   with
     Global => null,
     Pre    => Same_Size (Model, F) and then I <= F.Num_Rows
       and then J <= F.Num_Vars;

   --  Notes where A has entries.
   procedure Load (Model : Dense_Problem; F : in out Factors)
   with
     Global => null,
     Pre    => Same_Size (Model, F);

   --  Notes the entries themselves, once the scales are set.
   procedure Load_Values (Model : Dense_Problem; F : in out Factors)
   with
     Global => null,
     Pre    => Same_Size (Model, F);

   --  Computes the factors for the basis of the variables that are Basic.
   --  Those that depend on the others leave it, and slacks take their place.
   --  B_Var: the variable at each position of the basis
   procedure Factorize
     (Model     : Dense_Problem;
      F         : in out Factors;
      Col_Place : in out Place_Vector;
      Row_Place : in out Place_Vector;
      B_Var     : in out Variable_Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, F)
       and then Col_Place'First = 1 and then Col_Place'Last = F.Num_Vars
       and then Row_Place'First = 1 and then Row_Place'Last = F.Num_Rows
       and then B_Var'First = 1 and then B_Var'Last = F.Num_Rows;

   --  Y becomes the solution Z of B * Z = Y.
   procedure Solve (F : Factors; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = F.Num_Rows;

   --  Y becomes the solution Z of Z * B = Y.
   procedure Solve_Transposed (F : Factors; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = F.Num_Rows;

   --  The same as Solve, for the column Y of a variable that may enter the
   --  basis. Update needs what this keeps.
   procedure Solve_Entering (F : in out Factors; Y : in out Number_Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = F.Num_Rows;

   --  Y: row R of the inverse of B. Update needs what this keeps.
   procedure Solve_Row
     (F : in out Factors; R : Index; Y : out Number_Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = F.Num_Rows
       and then R <= F.Num_Rows;

   --  There is no room for another update: Factorize has to come first.
   function Is_Full (F : Factors) return Boolean is
     (F.Num_Updates >= Max_Updates)
   with Global => null;

   --  The column at position R gives way to the last one that Solve_Entering
   --  got. The last call of Solve_Row was for R. Pivot: entry R of what
   --  Solve_Entering made of the column. Nothing happens if F is full.
   procedure Update (F : in out Factors; R : Index; Pivot : Number)
   with
     Global => null,
     Pre    => R <= F.Num_Rows;

   --  Y + Factor * column J of A
   procedure Add_Column
     (Model  : Dense_Problem;
      F      : Factors;
      J      : Index;
      Factor : Number;
      Y      : in out Number_Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, F) and then J <= F.Num_Vars
       and then Y'First = 1 and then Y'Last = F.Num_Rows;

   --  Line + Sign * Y * A
   procedure Add_Rows
     (F    : Factors;
      Sign : Number;
      Y    : Number_Vector;
      Line : in out Number_Vector)
   with
     Global => null,
     Pre    => abs Sign <= 1.0
       and then Y'First = 1 and then Y'Last = F.Num_Rows
       and then Line'First = 1 and then Line'Last = F.Num_Vars;

end Optimization.Basis;
