pragma Ada_2022;

with Ada.Command_Line;
with Ada.Text_IO;
with Certificate_Tests;
with Flow_Tests;
with Interfaces.C;
with LP_Tests;
with MIP_Tests;
with Optimization_C;
pragma Unreferenced (Optimization_C);  --  the C tests call it
with QP_Tests;
with Test_Support;

--  usage: test_suite [--stop] [group...], with the groups certificates, flow,
--  lp, mip, qp and c_api; all of them by default. They do not depend on each
--  other and can run at the same time. --stop ends the run at the first
--  failure, which is enough to detect a mutant (adamutant.toml).
procedure Test_Suite is
   use Ada.Command_Line;
   use type Interfaces.C.int;

   --  tests/c/test_c_api.c
   function Test_C_API
     (Stop_At_Failure : Interfaces.C.int) return Interfaces.C.int
   with Import, Convention => C, External_Name => "test_c_api";

   Is_Chosen : Boolean := False;

   procedure Run (Group : String) is
   begin
      if Group = "certificates" then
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
           (Test_C_API (Boolean'Pos (Test_Support.Stop_At_Failure)) = 0,
            "the tests of the C API");
      else
         Test_Support.Check (False, "there is no group " & Group);
      end if;
   end Run;
begin
   for I in 1 .. Argument_Count loop
      if Argument (I) = "--stop" then
         Test_Support.Stop_At_Failure := True;
      else
         Run (Argument (I));
         Is_Chosen := True;
      end if;
   end loop;
   if not Is_Chosen then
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
