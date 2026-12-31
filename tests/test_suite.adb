pragma Ada_2022;

with Ada.Command_Line;
with Ada.Text_IO;
with Certificate_Tests;
with Flow_Tests;
with LP_Tests;
with MIP_Tests;
with QP_Tests;
with Test_Support;

--  usage: test_suite [group...], with the groups certificates, flow, lp, mip
--  and qp; all of them by default. They do not depend on each other and can
--  run at the same time.
procedure Test_Suite is
   use Ada.Command_Line;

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
      else
         Test_Support.Check (False, "there is no group " & Group);
      end if;
   end Run;
begin
   if Argument_Count = 0 then
      Run ("certificates");
      Run ("flow");
      Run ("lp");
      Run ("mip");
      Run ("qp");
   else
      for I in 1 .. Argument_Count loop
         Run (Argument (I));
      end loop;
   end if;
   if Test_Support.Failures > 0 then
      Ada.Text_IO.Put_Line ("failures:" & Test_Support.Failures'Image);
      Set_Exit_Status (Failure);
   end if;
end Test_Suite;
