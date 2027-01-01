pragma Ada_2022;

with Ada.Command_Line;
with Ada.Text_IO;
with Certificate_Tests;
with Contract_Tests;
with Flow_Tests;
with Interfaces.C;
with LP_Tests;
with MIP_Tests;
with Optimization_C;
pragma Unreferenced (Optimization_C);  --  the C tests call it
with QP_Tests;
with Test_Support;

--  usage: test_suite [--stop] [group...], with the groups contracts (not in
--  test_suite_fast, see optimization_tests.gpr), certificates, flow, lp, mip,
--  qp and c_api; all of them by default. They do not depend on each other and
--  can run at the same time. --stop ends the run at the first failure, which
--  is enough to detect a mutant (adamutant.toml).
--
--  test_suite --try GROUP FIRST LAST runs the random problems with these
--  numbers instead, of any group but contracts and c_api.
procedure Test_Suite is
   use Ada.Command_Line;
   use type Interfaces.C.int;

   --  tests/c/test_c_api.c
   function Test_C_API
     (Stop_At_Failure, Slow_Library : Interfaces.C.int)
      return Interfaces.C.int
   with Import, Convention => C, External_Name => "test_c_api";

   Is_Chosen : Boolean := False;

   procedure Run (Group : String) is
   begin
      if Group = "contracts" then
         Contract_Tests.Run;
      elsif Group = "certificates" then
         Certificate_Tests.Run;
      elsif Group = "flow" then
         Flow_Tests.Run;
      elsif Group = "lp" then
         LP_Tests.Run;
      elsif Group = "mip" then
         MIP_Tests.Run;
      elsif Group = "qp" then
         QP_Tests.Run;
      elsif Group = "c_api" then
         Test_Support.Check
           (Test_C_API
              (Boolean'Pos (Test_Support.Stop_At_Failure),
               Boolean'Pos (Test_Support.Checks_Contracts)) = 0,
            "the tests of the C API");
      else
         Test_Support.Check (False, "there is no group " & Group);
      end if;
   end Run;

   procedure Try (Group : String; Number : Positive) is
      Before : constant Natural := Test_Support.Failures;
   begin
      if Group = "certificates" then
         Certificate_Tests.Try (Number);
      elsif Group = "flow" then
         Flow_Tests.Try (Number);
      elsif Group = "lp" then
         LP_Tests.Try (Number);
      elsif Group = "mip" then
         MIP_Tests.Try (Number);
      elsif Group = "qp" then
         QP_Tests.Try (Number);
      else
         Test_Support.Check (False, "there is no random group " & Group);
      end if;
      if Test_Support.Failures > Before then
         Ada.Text_IO.Put_Line ("in number" & Number'Image);
      end if;
   end Try;
begin
   if Argument_Count = 4 and then Argument (1) = "--try" then
      for Number in Positive'Value (Argument (3))
        .. Positive'Value (Argument (4))
      loop
         Try (Argument (2), Number);
      end loop;
      Test_Support.Report (Argument (2));
      Is_Chosen := True;
   end if;
   for I in 1 .. (if Is_Chosen then 0 else Argument_Count) loop
      if Argument (I) = "--stop" then
         Test_Support.Stop_At_Failure := True;
      else
         Run (Argument (I));
         Is_Chosen := True;
      end if;
   end loop;
   if not Is_Chosen then
      if Test_Support.Checks_Contracts then
         Run ("contracts");
      end if;
      Run ("certificates");
      Run ("flow");
      Run ("lp");
      Run ("mip");
      Run ("qp");
      Run ("c_api");
   end if;
   if Test_Support.Failures > 0 then
      Ada.Text_IO.Put_Line ("failures:" & Test_Support.Failures'Image);
      Set_Exit_Status (Failure);
   end if;
end Test_Suite;
