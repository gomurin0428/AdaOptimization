pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  AdaOptimization: mathematical optimization in Ada 2022 and SPARK, without
--  dynamic memory allocation, recursion or foreign libraries.
--
--  * Optimization.Flow: assignment, minimum-cost flow and transportation
--    problems in exact 64-bit integer arithmetic.
--  * Optimization.LP: linear programs, by a bounded two-phase simplex method.
--  * Optimization.MIP: mixed-integer linear programs, by branch and bound
--    over a node pool of fixed size.
--  * Optimization.QP: convex quadratic programs, by an active-set method.
--  * Optimization.Certificates: checks the answers of the floating-point
--    solvers (and of any other solver) apart from how they were found.
--
--  docs/formulations.md defines the problems and the signs of the dual
--  values; docs/assurance.md says what is proved and what is not.
package Optimization
  with Pure, SPARK_Mode, Always_Terminates
is
   type Objective_Sense is (Minimize, Maximize);

   --  What a solver can say about a problem. An answer whose name ends in
   --  _Verified has passed a check that does not depend on how the solver
   --  found it: with certificates that hold in exact real arithmetic for the
   --  floating-point solvers, one for each node in Optimization.MIP, and in
   --  exact integers for the network flows. A solver that finds an answer but
   --  cannot verify it says Numerical_Difficulties.
   type Solve_Status is
     (Optimal_Verified,
      --  The best possible objective value, within the tolerances
      Feasible_Suboptimal,
      --  A feasible point, but a limit ended the search for a better one
      Infeasible_Verified,
      --  No point satisfies the constraints
      Unbounded_Verified,
      --  The objective improves without limit
      Iteration_Limit,
      --  The iterations or nodes allowed were used up without an answer
      Numerical_Difficulties,
      --  Rounding errors kept the solver from an answer it could verify
      Nonconvex_Objective,
      --  Optimization.QP: the quadratic term is not positive semidefinite
      Invalid_Model);
      --  The problem does not meet the rules for its type, such as a lower
      --  bound above its upper bound

end Optimization;
