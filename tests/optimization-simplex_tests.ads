pragma Ada_2022;

--  The state of the simplex method for linear programs after every pivot. The
--  solvers check their answers, and start again if one is wrong: a mistake
--  here can cost pivots and leave every answer right. Optimization.Simplex is
--  private, so that only a child of Optimization can test it.
package Optimization.Simplex_Tests is

   procedure Run;

end Optimization.Simplex_Tests;
