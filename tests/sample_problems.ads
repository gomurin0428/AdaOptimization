pragma Ada_2022;

with Optimization.Types;

--  Random problems with small whole numbers as data, most of them built
--  around an answer that is known to be right
package Sample_Problems is
   use Optimization.Types;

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

   --  No point meets the rows, which Answer.Farkas proves.
   procedure Set_Infeasible (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer) and then Model.Num_Rows >= 1;

   --  From Answer.X, the objective improves without end along Answer.Ray.
   procedure Set_Unbounded (Model : out Dense_Problem; Answer : out Solution)
   with Pre => Same_Shape (Model, Answer);

end Sample_Problems;
