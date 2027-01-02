pragma Ada_2022;

--  The factors of the basis by themselves. The solvers look at what they get
--  from these, and compute them again if it is not exact enough: a mistake can
--  make them slower and leave their answers as they are. Optimization.Basis is
--  private, so that only a child of Optimization can test it.
package Optimization.Basis_Tests is

   procedure Run;

end Optimization.Basis_Tests;
