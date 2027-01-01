pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Basis;
with Optimization.Tableau;
with Optimization.Types;

--  The revised simplex method for linear programs: the dual method first, with
--  some costs shifted if the prices do not have the right signs for it, and
--  then the primal method for what is left.
--
--  Nothing here is proved to find an optimum. What is proved is that every
--  step ends, stays within its arrays and overflows nothing, whatever the
--  state has in it; the answers are for Optimization.Certificates to check.
private package Optimization.Simplex
  with SPARK_Mode, Always_Terminates
is
   use Optimization.Basis;
   use Optimization.Tableau;
   use Optimization.Types;

   type State (Num_Vars : Index; Num_Rows : Dimension) is record
      F : Factors (Num_Vars, Num_Rows);

      --  1 .. Num_Vars are the variables X; the rest are the slacks of the
      --  rows, S = -A * X.
      B_Var     : Variable_Vector (1 .. Num_Rows) := [others => 1];
      Col_Place : Place_Vector (1 .. Num_Vars) := [others => At_Lower];
      Row_Place : Place_Vector (1 .. Num_Rows) := [others => Basic];

      Col_Low, Col_High : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Row_Low, Row_High : Number_Vector (1 .. Num_Rows) := [others => 0.0];

      --  At each position of the basis: the value, the bounds and the cost of
      --  the variable, and how fast it changes with the one that moves
      B_Value, B_Low, B_High, B_Cost, B_Way : Number_Vector (1 .. Num_Rows) :=
        [others => 0.0];
      Weight : Number_Vector (1 .. Num_Rows) := [others => 1.0];

      Cost, Cost_Size : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Cost_Scale      : Scale_Factor := 1.0;

      --  The multipliers of the rows, and what they leave of the costs
      Row_Price : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Col_Price : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  For the primal method: about how far all variables move, squared,
      --  when the one of this row or column moves by one (Devex)
      Row_Weight : Number_Vector (1 .. Num_Rows) := [others => 1.0];
      Col_Weight : Number_Vector (1 .. Num_Vars) := [others => 1.0];

      --  The column and the row of a pivot, and room for more
      Column : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Row    : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Other  : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Line   : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Saved  : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  Where Column, Row and Line are not zero
      Column_Size, Row_Size, Line_Size : Dimension := 0;
      Column_List, Row_List : Index_Vector (1 .. Num_Rows) := [others => 1];
      Line_List             : Index_Vector (1 .. Num_Vars) := [others => 1];

      --  The variables that may enter the basis in the dual method, how fast
      --  the price of each falls, and how much is left of it. No more than
      --  Num_Vars variables are outside the basis.
      Candidate : Variable_Vector (1 .. Num_Vars) := [others => 1];
      Rate      : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Left      : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      Is_Loaded : Boolean := False;
   end record;

   function Same_Size (Model : Dense_Problem; S : State) return Boolean is
     (S.Num_Vars = Model.Num_Vars and then S.Num_Rows = Model.Num_Rows)
   with Global => null;

   function Num_All (S : State) return Variable is (S.Num_Vars + S.Num_Rows)
   with Global => null;

   --  Scales, and the basis of the slacks with every X at its lower bound
   procedure Start (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S);

   --  The costs in Model. Start leaves them open.
   procedure Set_Costs (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S);

   --  New factors for the same basis
   procedure Refactor (Model : Dense_Problem; S : in out State)
   with Global => null, Pre => Same_Size (Model, S);

   --  Optimizes from the basis in S. Use_Dual: with the dual method first, if
   --  the prices allow it
   procedure Run
     (Model          : Dense_Problem;
      S              : in out State;
      Slack          : Slack_Size;
      Use_Dual       : Boolean;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, S) and then Count <= Max_Iterations,
     Post   => Count <= Max_Iterations;

   --  The point that the basis stands for
   procedure Get_Point
     (Model : Dense_Problem; S : in out State; X : in out Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, S)
       and then X'First = 1 and then X'Last = S.Num_Vars;

   --  Factor times the multipliers of the rows: the prices after Optimal, the
   --  proof that no point is feasible after Infeasible
   procedure Get_Multipliers
     (S : State; Factor : Number; Y : out Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = S.Num_Rows;

   --  After Unbounded: the direction without end
   procedure Get_Ray
     (Model : Dense_Problem; S : in out State; Ray : in out Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, S)
       and then Ray'First = 1 and then Ray'Last = S.Num_Vars;

end Optimization.Simplex;
