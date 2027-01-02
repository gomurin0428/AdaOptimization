pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Types;

--  The dictionary of the simplex method, with which the solver of quadratic
--  programs works, and that method itself as far as to a feasible point. The
--  numbers and the shifts are also those of Optimization.Simplex.
--
--  Nothing here is proved to find an optimum. What is proved is that every
--  step ends, stays within its arrays and overflows nothing; the answers are
--  for Optimization.Certificates to check.
private package Optimization.Tableau
  with SPARK_Mode, Always_Terminates
is
   use Optimization.Types;

   -------------
   -- Numbers --
   -------------

   --  Every number of the dictionary. Results are clamped to this range, so
   --  that no operation can overflow; a clamped number is wrong, which the
   --  check of the answer finds.
   Limit : constant := 1.0E100;
   subtype Number is Long_Float range -Limit .. Limit;

   type Number_Matrix is
     array (Positive range <>, Positive range <>) of Number;
   type Number_Vector is array (Positive range <>) of Number;

   --  Powers of two, so that scaling does not round
   subtype Scale_Factor is Long_Float range 2.0 ** (-70) .. 2.0 ** 70;
   type Scale_Vector is array (Positive range <>) of Scale_Factor;

   --  A scaled bound of this size is no bound.
   No_Bound : constant := Limit;

   --  Smaller pivots would magnify rounding errors too much.
   Pivot_Floor : constant := 1.0E-9;

   --  How long the objective may stand still before the search for the next
   --  pivot changes to Bland's rule, which cannot cycle
   Patience : constant := 30;

   function Clamp (X : Long_Float) return Number is
     (if X <= Limit then (if X >= -Limit then X else -Limit) else Limit)
   with Global => null;

   function Plus_Product (S, A, B : Number) return Number is
     (Clamp (S + A * B))
   with Global => null;

   --  A tolerance
   subtype Small_Number is Long_Float range 0.0 .. 1.0;

   --  What a multiplier is at least if it is more than a rounding error,
   --  relative to the sizes of the terms of its sum
   Row_Noise : constant := 1.0E-14;

   --  The same for a reduced cost. What the method takes for zero has to be
   --  zero for the certificates too, whose own rounding errors need some room
   --  below their tolerance.
   function Col_Noise (Tolerance : Tolerances) return Small_Number is
     (Long_Float'Min (1.0E-12, 0.25 * Tolerance.Rounding))
   with Global => null;

   function Has_Low (Low : Number) return Boolean is (Low > -No_Bound);
   function Has_High (High : Number) return Boolean is (High < No_Bound);

   --  How far a value may be beyond Bound and count as within it
   function Margin (Bound : Number; Tolerance : Small_Number) return Number is
     (Tolerance * Long_Float'Max (1.0, abs Bound))
   with Global => null;

   --  How far a value may be beyond its bound in each of the passes that a
   --  solver makes until an answer proves right. The last pass allows nearly
   --  as much as the check of the answer.
   function Pass_Tolerance
     (Pass : Positive; Tolerance : Tolerances) return Small_Number
   is
     (case Pass is
         when 1 | 2  => Long_Float'Min (1.0E-9, 0.1 * Tolerance.Primal),
         when 3      => Long_Float'Min (1.0E-11, 0.01 * Tolerance.Primal),
         when others => 0.9 * Tolerance.Primal)
   with Global => null;

   --  What a value that is beyond a bound adds to its distance from there per
   --  unit: -1.0 below the lower one, 1.0 above the upper one, or 0.0 if it is
   --  within both
   function Way_Out
     (Value, Low, High : Number; Tolerance : Small_Number) return Number
   is
     (if Value < Low - Margin (Low, Tolerance) then -1.0
      elsif Value > High + Margin (High, Tolerance) then 1.0
      else 0.0)
   with Global => null;

   --  Where a value that changes at Rate has to stop: at the bound ahead, or
   --  at the one that it violates if it moves towards that. Stop is No_Bound
   --  in size if there is none.
   function Stop_Of
     (Value, Low, High, Rate : Number; Tolerance : Small_Number) return Number
   is
     (if Rate > 0.0
      then (if Value < Low - Margin (Low, Tolerance) then Low
            elsif Value <= High + Margin (High, Tolerance) then High
            else No_Bound)
      else (if Value > High + Margin (High, Tolerance) then High
            elsif Value >= Low - Margin (Low, Tolerance) then Low
            else -No_Bound))
   with Global => null;

   --  The largest step at which a value is beyond Bound by at most Tolerance
   function Late_Step
     (Value, Bound, Rate : Number; Tolerance : Small_Number) return Number
   is
     (Clamp ((abs (Bound - Value) + Margin (Bound, Tolerance)) / abs Rate))
   with
     Global => null,
     Pre    => abs Rate >= Pivot_Floor;

   --  The step at which it is there; negative if it is already beyond it
   function Exact_Step (Value, Bound, Rate : Number) return Number is
     (Clamp ((Bound - Value) / Rate))
   with
     Global => null,
     Pre    => abs Rate >= Pivot_Floor;

   --  How far X is beyond its bounds
   function Excess (X, Low, High : Number) return Number is
     (if X < Low then Clamp (Low - X)
      elsif X > High then Clamp (X - High)
      else 0.0)
   with Global => null;

   --  The power of two (between 2 ** (-31) and 2 ** 31) that brings the
   --  geometric mean of two sizes closest to one, or 1.0 if one of them is
   --  zero
   function Balance (Least, Greatest : Number) return Scale_Factor
   with
     Global => null,
     Post   => Balance'Result in 2.0 ** (-31) .. 2.0 ** 31;

   ------------
   -- Shifts --
   ------------

   --  The proof of an answer multiplies the reduced cost of each variable X
   --  with the bound that its sign selects. For a variable between its bounds
   --  this cost is zero, but the multipliers are rounded: the sign is that of
   --  a rounding error, and the product is large if that selects a bound far
   --  away. Since no multipliers are exact, the proof needs some that leave
   --  such a variable a cost which is surely on the side of the nearer bound,
   --  or of an absent one, which costs nothing. These are the multipliers for
   --  a problem in which the variable costs a little less, or more.

   --  The radius that the proof gives a reduced cost: 2.0 ** (-51) times
   --  Sums, the sizes of all its products and partial sums
   --  (Linalg.Add_Product)
   function Price_Error (Sums : Number) return Number is
     (Clamp (2.0 * Long_Float'Model_Epsilon * Sums))
   with Global => null;

   --  A bound as Certificates.Add_Bound_Term counts it
   function Counted (Bound : Number) return Number is
     (if abs Bound < No_Bound then Bound else 0.0)
   with Global => null;

   --  What the proof loses on a variable with the value X if its reduced cost
   --  is Price, which the proof knows but for Error: the difference of
   --  Price * X and what Certificates.Add_Bound_Term counts. Without a bound
   --  it is the same for both signs, and no shift would help.
   function Loss (Price, Error, X, Low, High : Number) return Number is
     (if Has_Low (Low) or else Has_High (High)
      then Clamp
        (abs Clamp
           (Price * (X - Counted (if Price >= 0.0 then Low else High)))
         + Clamp (Error * Long_Float'Max
             ((if Price > -Error then abs Counted (Low) else 0.0),
              (if Price < Error then abs Counted (High) else 0.0))))
      else 0.0)
   with Global => null;

   --  How much more the variable should cost for the method than it does, if
   --  that is Old now and its reduced cost in the proof is Price: Old, unless
   --  the proof can lose more than Most on the variable without a shift, but
   --  no more with one, or no more than it does now. Up to the size Zero, the
   --  method takes a price for zero, and up to the size Allowed the proof
   --  takes one whose sign selects an absent bound.
   function Shift_For
     (Old, Price, Error, Zero, Allowed, X, Low, High, Most : Number)
      return Number
   with Global => null;

   --------------------
   -- The dictionary --
   --------------------

   --  1 .. Num_Vars are the variables X; the rest are the rows A * X.
   subtype Variable is Positive range 1 .. 2 * Max_Dimension;
   type Variable_Vector is array (Positive range <>) of Variable;

   --  A variable outside the basis is at one of its bounds, at zero, or
   --  anywhere. Only a quadratic objective needs the last two for a variable
   --  that has bounds.
   type Place is (Basic, At_Lower, At_Upper, At_Zero, Between);
   type Place_Vector is array (Positive range <>) of Place;

   --  What Find_Point knows besides the dictionary. It leaves this there if it
   --  stops at its limit, and goes on from there the next time, with the
   --  pivots that would have come next.
   type Progress is record
      Is_Stopped : Boolean := False;

      --  Pivots in a row that did not get any further
      Idle       : Natural := 0;

      --  The values come from T, and not from the values before a pivot.
      Is_Fresh   : Boolean := True;

      --  How often the prices from A itself may still lead to another step or
      --  to shifts. Without a limit, two bases that the tolerances judge
      --  differently could follow each other for ever.
      Chances    : Natural := 0;

      --  How often values that are not fresh were within their bounds. Fresh
      --  ones may be outside after all, and this, too, could go on for ever.
      Returns    : Natural := 0;

      --  The column that moves next, and where; 0 if that is still open
      Q          : Dimension := 0;
      Rises      : Boolean := False;
   end record;

   --  Each basic variable as a sum over the others,
   --    B_Value (I) = sum of T (I, J) * N_Value (J).
   --  There is no constant term, since the rows are variables with bounds of
   --  their own. T thus depends on A and on the basis only, which is what
   --  solving again with other bounds or costs relies on.
   type Dictionary (Num_Vars : Index; Num_Rows : Dimension) is record
      T : Number_Matrix (1 .. Num_Rows, 1 .. Num_Vars) :=
        [others => [others => 0.0]];

      --  The variable of each row and each column of T
      B_Var : Variable_Vector (1 .. Num_Rows) := [others => 1];
      N_Var : Variable_Vector (1 .. Num_Vars) := [others => 1];

      --  Where the variables X and the rows are
      Col_Place : Place_Vector (1 .. Num_Vars) := [others => At_Zero];
      Row_Place : Place_Vector (1 .. Num_Rows) := [others => At_Zero];

      --  The values that Keep_Values found the last time
      Col_Value : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Row_Value : Number_Vector (1 .. Num_Rows) := [others => 0.0];

      B_Value, B_Low, B_High : Number_Vector (1 .. Num_Rows) :=
        [others => 0.0];
      N_Value, N_Low, N_High : Number_Vector (1 .. Num_Vars) :=
        [others => 0.0];

      --  The costs of the variables X; there are none on the way to a feasible
      --  point. Each can be a sum: Cost_Size has the sizes of its terms, and
      --  Cost_Sums those of its products and of its partial sums, which the
      --  rounding errors depend on (Price_Error).
      Cost, Cost_Size : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Cost_Sums       : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  The costs of the basic variables, and what a unit of each of the
      --  others adds to the cost if the basic ones follow it
      B_Cost : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Price  : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  What these costs have more than Cost (Set_Shifts)
      Shift : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  The prices from A itself, in place of T, when the method comes to
      --  its end: the multipliers of the rows, and what they leave of the
      --  costs of the variables X, with the sizes of these sums as above
      Row_Price           : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      Col_Price, Col_Size : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Col_Sums            : Number_Vector (1 .. Num_Vars) := [others => 0.0];
      Noise               : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  The way that the values go next
      B_Way : Number_Vector (1 .. Num_Rows) := [others => 0.0];
      N_Way : Number_Vector (1 .. Num_Vars) := [others => 0.0];

      --  X (J) = Col_Scale (J) * its scaled value; the scaled value of row I
      --  is Row_Scale (I) * its value.
      Col_Scale  : Scale_Vector (1 .. Num_Vars) := [others => 1.0];
      Row_Scale  : Scale_Vector (1 .. Num_Rows) := [others => 1.0];
      Cost_Scale : Scale_Factor := 1.0;

      --  The Col_Noise for the tolerances of the solve
      Col_Noise : Small_Number := 0.0;

      --  Pivots since T was last computed from A; T is a dictionary only if
      --  Is_Loaded.
      Pivots    : Natural := 0;
      Is_Loaded : Boolean := False;
      Now       : Progress;
   end record;

   --  Every variable of the dictionary exists.
   function Is_Dictionary (D : Dictionary) return Boolean is
     ((for all I in 1 .. D.Num_Rows =>
         D.B_Var (I) <= D.Num_Vars + D.Num_Rows)
      and then
      (for all J in 1 .. D.Num_Vars =>
         D.N_Var (J) <= D.Num_Vars + D.Num_Rows))
   with Global => null;

   --  T is computed from A again after as many pivots as that costs, or after
   --  100 in a small problem.
   function Refresh_Interval (D : Dictionary) return Positive is
     (Positive'Max (100, D.Num_Rows))
   with Global => null;

   function Is_Row (D : Dictionary; V : Variable) return Boolean is
     (V > D.Num_Vars)
   with Global => null;

   function Same_Size (Model : Dense_Problem; D : Dictionary) return Boolean
   is
     (D.Num_Vars = Model.Num_Vars and then D.Num_Rows = Model.Num_Rows)
   with Global => null;

   function Place_Of (D : Dictionary; V : Variable) return Place is
     (if Is_Row (D, V) then D.Row_Place (V - D.Num_Vars)
      else D.Col_Place (V))
   with
     Global => null,
     Pre    => V <= D.Num_Vars + D.Num_Rows;

   procedure Put (D : in out Dictionary; V : Variable; Where : Place)
   with
     Global => null,
     Pre    => V <= D.Num_Vars + D.Num_Rows and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  These bring the elements of each row, those of column J, or the
   --  largest cost close to one.

   procedure Scale_Rows (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D);

   procedure Scale_Column
     (Model : Dense_Problem; D : in out Dictionary; J : Index)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then J <= D.Num_Vars;

   procedure Scale_Costs (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D);

   --  The basis of the rows. Set_Bounds then finds a place for every variable
   --  X.
   procedure Start (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D),
     Post   => Is_Dictionary (D);

   --  Exchanges the variables of row R and column Q in T and, as a further
   --  row, in Price.
   procedure Exchange (D : in out Dictionary; R, Q : Index)
   with
     Global => null,
     Pre    => R <= D.Num_Rows and then Q <= D.Num_Vars
       and then abs D.T (R, Q) >= Pivot_Floor
       and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  Computes T from A again for the same basis. A variable that would need
   --  too small a pivot stays out of it; Set_Bounds then finds a place for it.
   procedure Refactor (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D),
     Post   => Is_Dictionary (D);

   --  The values of the variables outside the basis, for Set_Bounds after a
   --  Refactor
   procedure Keep_Values (D : in out Dictionary)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  Puts every variable outside the basis at the bound that it was at, if
   --  that still exists, or as close to its kept value as its bounds allow if
   --  it was Between them. If it was nowhere yet, it starts as close to zero
   --  as they allow. The others become Basic.
   procedure Set_Bounds (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   procedure Set_Values (D : in out Dictionary)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  The costs of the basic variables
   procedure Set_Basic_Costs (D : in out Dictionary)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  The same, and each unit by which one of them is beyond a bound costs one
   --  more: without other costs, the sum is how far the values are from a
   --  feasible point.
   procedure Set_Distance_Costs
     (D          : in out Dictionary;
      Tolerance  : Small_Number;
      Is_Outside : out Boolean)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  The prices for the costs of the basic variables
   procedure Set_Prices (D : in out Dictionary)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  Row_Price for the same costs, from Price. Corrections make up for the
   --  error of T: they bring the reduced costs of the basic variables back to
   --  zero, or close to it relative to their terms. What is no more than a
   --  rounding error becomes zero.
   procedure Set_Row_Prices (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  Price from Row_Price and A, with the same treatment of rounding errors
   procedure Set_True_Prices (Model : Dense_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  Sets Shift where it is of use (Shift_For) if the proof would not do
   --  without; Is_Changed if there is another such variable. Room is how much
   --  the proof may lose on all variables together. A price up to Zero counts
   --  as zero for the method. Uses what Set_True_Prices leaves.
   procedure Set_Shifts
     (D          : in out Dictionary;
      Room       : Number;
      Zero       : Small_Number;
      Is_Changed : out Boolean)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   -----------------------
   -- Steps and answers --
   -----------------------

   --  The column whose change lowers the cost fastest per unit, or with
   --  Bland's rule the first variable that lowers it at all; 0 if none does.
   procedure Choose_Column
     (D         : Dictionary;
      Bland     : Boolean;
      Tolerance : Small_Number;
      Q         : out Dimension;
      Rises     : out Boolean)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Q <= D.Num_Vars;

   --  What stops the way of the values first: the variable of row R or that
   --  of column K at its bound Stop (the other one is 0), or nothing if both
   --  are 0. Among the rows that stop it at almost the same step, the one
   --  that moves fastest is taken (Harris), or the first variable with
   --  Bland's rule; a column comes before any row.
   procedure Choose_Stop
     (D         : Dictionary;
      Bland     : Boolean;
      Tolerance : Small_Number;
      R, K      : out Dimension;
      Stop      : out Number;
      Step      : out Number)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => R <= D.Num_Rows and then K <= D.Num_Vars
       and then (if R /= 0 then abs D.B_Way (R) >= Pivot_Floor);

   --  The way of the basic variables that follows from that of the others
   procedure Set_Basic_Way (D : in out Dictionary)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  Moves all values by Step along their way.
   procedure Advance (D : in out Dictionary; Step : Number)
   with
     Global => null,
     Pre    => Is_Dictionary (D),
     Post   => Is_Dictionary (D) and then D.T = D.T'Old;

   --  Column K stays at its bound Stop.
   procedure Stop_Column (D : in out Dictionary; K : Index; Stop : Number)
   with
     Global => null,
     Pre    => K <= D.Num_Vars and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   --  The variable of row R stays at its bound Stop, outside the basis; that
   --  of column Q takes its place.
   procedure Swap (D : in out Dictionary; R, Q : Index; Stop : Number)
   with
     Global => null,
     Pre    => R <= D.Num_Rows and then Q <= D.Num_Vars
       and then abs D.T (R, Q) >= Pivot_Floor
       and then Is_Dictionary (D),
     Post   => Is_Dictionary (D);

   type Outcome is (Optimal, Infeasible, Unbounded, Stopped, Failed);

   --  The simplex method with the distance of the values from a feasible point
   --  as the only cost: pivots until they are at one (Optimal), or until
   --  nothing takes them closer (Infeasible; Row_Price is the proof), or until
   --  Count is Max_Iterations. If the last Find_Point ended like that, it goes
   --  on from there.
   procedure Find_Point
     (Model          : Dense_Problem;
      D              : in out Dictionary;
      Tolerance      : Small_Number;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then Count <= Max_Iterations,
     Post   => Is_Dictionary (D) and then Count <= Max_Iterations
       and then D.Now.Is_Stopped = (Ending = Stopped);

   --  S + A * B, clamped to the range of an answer
   function Plus_Wide (S, A, B : Finite_Float) return Finite_Float is
     (Long_Float'Max
        (Finite_Float'First, Long_Float'Min (Finite_Float'Last, S + A * B)))
   with Global => null;

   --  An answer without any numbers, set part by part: an aggregate of this
   --  size would need memory of its own.
   procedure Clear
     (Answer     : out Solution;
      Status     : Solve_Status;
      Iterations : Natural)
   with
     Global => null,
     Post   => Answer.Status = Status and then Answer.Iterations = Iterations;

   --  X, the value of a variable, or its bound if X is beyond that by a
   --  rounding error. Without a bound, X can be larger than Infinity_Bound.
   function Within_Bounds
     (Model : Dense_Problem; V : Index; X : Finite_Float) return Finite_Float
   is
     (if Has_Lower (Model.Lower (V)) and then X < Model.Lower (V)
      then Model.Lower (V)
      elsif Has_Upper (Model.Upper (V)) and then X > Model.Upper (V)
      then Model.Upper (V)
      else X)
   with
     Global => null,
     Pre    => V <= Model.Num_Vars;

   --  X from the values of the dictionary. The variables outside the basis
   --  are exactly at their bounds.
   procedure Show_Point
     (Model : Dense_Problem; D : Dictionary; X : in out Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then X'First = 1 and then X'Last = Model.Num_Vars;

   --  The same, but corrections of the other variables make up for the error
   --  of T: they bring each row outside the basis back to its value. What a
   --  row misses by rounding errors alone stays, because a correction for it
   --  could be more than all of a variable with a small value. Uses Price.
   procedure Get_Point
     (Model : Dense_Problem; D : in out Dictionary; X : in out Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then X'First = 1 and then X'Last = Model.Num_Vars,
     Post   => Is_Dictionary (D);

   --  The multipliers of the rows, Row_Price, in the units of the problem and
   --  times Factor
   procedure Get_Multipliers
     (D : Dictionary; Factor : Number; Y : out Vector)
   with
     Global => null,
     Pre    => Y'First = 1 and then Y'Last = D.Num_Rows;

   --  The way of the values as one of the variables X. Corrections make up
   --  for the error of T: they keep the rows outside the basis in place.
   --  What is no more than a rounding error, or would leave a bound, becomes
   --  zero. Uses Price and Noise.
   procedure Get_Ray
     (Model : Dense_Problem; D : in out Dictionary; Ray : in out Vector)
   with
     Global => null,
     Pre    => Same_Size (Model, D) and then Is_Dictionary (D)
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars,
     Post   => Is_Dictionary (D);

end Optimization.Tableau;
