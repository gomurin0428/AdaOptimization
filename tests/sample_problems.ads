pragma Ada_2022;

with Optimization.Types;

--  Random problems with small whole numbers as data, most of them built
--  around an answer that is known to be right
package Sample_Problems is
   use Optimization.Types;

   --  The most variables, or rows, of the random problem with this number:
   --  every twentieth can have five times as many as usual.
   function Most (Usual, Number : Positive) return Positive is
     (if Number mod 20 = 0 then 5 * Usual else Usual);

   --  Anything: often infeasible or unbounded
   procedure Set_Random (Model : out Dense_Problem);

   --  A problem whose best point X and multipliers Row_Dual come first and
   --  fit together strictly: a variable or a row is at a bound exactly if it
   --  has a price there. Any other value of a multiplier proves nothing.
   procedure Set_Planted (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer);

   --  Q is a product of a random matrix with itself. Its rank is that of the
   --  matrix, up to Rank.
   procedure Set_Convex (Q : out Matrix; Rank : Dimension);

   --  The same with a quadratic term
   procedure Set_Planted
     (Model  : out Quadratic_Problem;
      Answer : out Solution;
      Rank   : Dimension)
   with Pre => Same_Shape (Model.Linear, Answer);

   --  Like Set_Planted, but the numbers have very different sizes, and often
   --  more bounds meet at the best point X than are needed for it. It need
   --  not be the only best point, and Row_Dual not the only multipliers.
   procedure Set_Hard (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer);

   procedure Set_Hard (Model : out Quadratic_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model.Linear, Answer);

   --  A system in steps of three variables: its two states X (K), and then
   --  its input U (K). The two rows of each step say how the system goes on:
   --  X (K) = A * X (K - 1) + B * U (K).
   function Has_Steps (Model : Quadratic_Problem) return Boolean is
     (Model.Num_Vars mod 3 = 0 and then Model.Num_Rows mod 2 = 0
      and then Model.Num_Vars / 3 = Model.Num_Rows / 2);

   --  Brings a system back to zero. Its states become smaller with each step,
   --  and after some of them smaller than the rounding errors of the first.
   procedure Set_Control (Model : out Quadratic_Problem)
   with Pre => Has_Steps (Model);

   --  The way of a point, its places and speeds, from measured places. The
   --  last speed and the last input change none of these: the input must be
   --  zero, and a price that makes it so, too.
   procedure Set_Track (Model : out Quadratic_Problem)
   with Pre => Has_Steps (Model);

   --  Numbers from the smallest to the largest that a problem may have. Most
   --  of these problems are too hard; no number on the way may overflow.
   procedure Set_Extreme (Model : out Dense_Problem);
   procedure Set_Extreme (Model : out Quadratic_Problem);

   --  The same problem in other units: each row and each variable is
   --  multiplied by a power of two between 2.0 ** (-10) and 2.0 ** 10. No
   --  number is rounded, and the objective stays as it is.
   procedure Change_Units (Model : in out Dense_Problem);
   procedure Change_Units (Model : in out Quadratic_Problem);

   --  The same problem with the opposites of some variables, each with a
   --  chance of one half, in their place
   procedure Turn_Around (Model : in out Dense_Problem);
   procedure Turn_Around (Model : in out Quadratic_Problem);

   --  Each variable and each row that has one bound gets another one that is
   --  far away. This changes nothing unless the problem is unbounded.
   procedure Set_Far_Bounds (Model : in out Dense_Problem);

   --  Another number in one place: a cost, the bounds of a variable or one
   --  side of a row. The upper bound of a variable can also go away, or far
   --  away.
   procedure Change (Model : in out Dense_Problem);

   --  Whether there is a direction towards such a bound in which the value
   --  of a best point stays what it is, however far one goes. Then the last
   --  digits of the coefficients decide what the value at the bound is, and
   --  there may be no proof. If Is_Empty, a direction in which the sides of
   --  all constraints stay what they are, whatever the value does.
   function Runs_Away
     (Model : Dense_Problem; Is_Empty : Boolean := False) return Boolean;
   function Runs_Away (Model : Quadratic_Problem) return Boolean;

   --  Problems with pivots that lead back to where they started, round and
   --  round. The way out is Bland's rule. Without it, the first of them
   --  (J. A. J. Hall and K. I. M. McKinnon, 2004) has no end; the second, if
   --  only the columns follow the rule, and the third (V. Chvatal, 1983), if
   --  only the rows do. Column 5 and the last row with numbers just keep the
   --  solvers from scaling the rest, which would lead out of the circle.
   subtype Circle is Positive range 1 .. 3;
   procedure Set_Circle
     (Model : out Dense_Problem; Number : Circle; Best : out Long_Float)
   with Pre => Model.Num_Vars >= 5 and then Model.Num_Rows = 4;

   --  The best point is (0, 0). X (2) has one bound, and that is far away: an
   --  optimum is proved only if its price surely has the other sign.
   One_Far_Bound : constant Dense_Problem :=
     (Num_Vars => 2,
      Num_Rows => 2,
      Sense    => Optimization.Minimize,
      Cost     => [3.0, -1.0],
      Lower    => [-Infinity_Bound, -Infinity_Bound],
      Upper    => [Infinity_Bound, 1.0E7],
      A        => [[-2.0, 3.0], [-1.0, 2.0]],
      Row_Min  => [-Infinity_Bound, 0.0],
      Row_Max  => [0.0, Infinity_Bound]);

   --  The objective falls with X (2) without end. It falls faster with X (1),
   --  but only up to a point so far away that rounding errors hide whether it
   --  is feasible.
   No_End : constant Dense_Problem :=
     (Num_Vars => 3,
      Num_Rows => 1,
      Sense    => Optimization.Minimize,
      Cost     => [-2.0, -1.0, 0.0],
      Lower    => [0.0, 0.0, 0.0],
      Upper    => [1.0E8, Infinity_Bound, Infinity_Bound],
      A        => [[3.0, 0.0, -7.0]],
      Row_Min  => [0.0],
      Row_Max  => [1.0]);

   --  No point meets the rows, which Answer.Farkas proves.
   procedure Set_Infeasible (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer) and then Model.Num_Rows >= 1;

   --  Takes out of such a problem what makes no difference to the proof: the
   --  rows with a zero in Farkas, and the variables that are in no other row.
   procedure Keep_Needed (Model : in out Dense_Problem; Farkas : Vector)
   with Pre => Farkas'First = 1 and then Farkas'Last = Model.Num_Rows;

   --  The last row leaves only the points at which the other rows are at their
   --  upper bounds, all of them but for a sum of Slack. If that is negative,
   --  there is no such point.
   procedure Set_Nearly_Infeasible
     (Model : out Dense_Problem; Slack : Long_Float)
   with Pre => Model.Num_Rows >= 2;

   --  From Answer.X, the objective improves without end along Answer.Ray.
   procedure Set_Unbounded (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer);

   --  Something in each part of the answer that no solver may leave there
   procedure Fill (Answer : out Solution);

   --  The parts that the status of an answer says nothing about are zero,
   --  and a bound that is not known is the one that no value is better than.
   function Is_Clear
     (Sense : Optimization.Objective_Sense; Answer : Solution)
      return Boolean;

end Sample_Problems;
