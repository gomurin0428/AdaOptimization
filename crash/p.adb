with Q;
procedure P is
   S : Q.Set with Ghost;
begin
   pragma Assert (for all C in S => True);
end P;
