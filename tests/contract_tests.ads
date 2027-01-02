pragma Ada_2022;

--  The contracts themselves: the public subprograms refuse sizes that do not
--  fit together, in every build, and the small functions that the contracts
--  are made of say what they should. Most of these are ghost functions, which
--  only the build that checks every contract runs.
package Contract_Tests is

   procedure Run;

end Contract_Tests;
