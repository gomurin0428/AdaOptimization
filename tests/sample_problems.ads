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

   --  No point meets the rows, which Answer.Farkas proves.
   procedure Set_Infeasible (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer) and then Model.Num_Rows >= 1;

   --  From Answer.X, the objective improves without end along Answer.Ray.
   procedure Set_Unbounded (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer);

   --  A status that no solver of linear or quadratic programs gives, and
   --  numbers in each part of the answer, none of which a solver may leave
   procedure Fill (Answer : in out Solution);

   --  The parts that the status of an answer says nothing about are zero.
   function Is_Clear (Answer : Solution) return Boolean;

end Sample_Problems;
