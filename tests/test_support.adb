pragma Ada_2022;

with Ada.Text_IO;
with Interfaces;

package body Test_Support is
   use Interfaces;

   function Checks_Contracts return Boolean is
      Result : Boolean := False;

      function Is_Run return Boolean is
      begin
         Result := True;
         return True;
      end Is_Run;
   begin
      pragma Assert (Is_Run);
      return Result;
   end Checks_Contracts;

   All_Failures, Failures_Before, Checks : Natural := 0;

   procedure Check (Condition : Boolean; Message : String) is
   begin
      Checks := Checks + 1;
      if not Condition then
         All_Failures := All_Failures + 1;
         Ada.Text_IO.Put_Line ("FAILED: " & Message);
         if Stop_At_Failure then
            raise Test_Failed with Message;
         end if;
      end if;
   end Check;

   procedure Report (Group : String) is
   begin
      Ada.Text_IO.Put_Line
        (Group & ":" & Checks'Image & " checks,"
         & Natural'Image (All_Failures - Failures_Before) & " failures");
      Checks := 0;
      Failures_Before := All_Failures;
   end Report;

   function Failures return Natural is (All_Failures);

   --  xorshift64*
   State : Unsigned_64 := 1;

   procedure Seed (Value : Positive) is
   begin
      State := Unsigned_64 (Value) * 16#9E37_79B9_7F4A_7C15#;
   end Seed;

   function Next return Unsigned_64 is
   begin
      State := State xor Shift_Right (State, 12);
      State := State xor Shift_Left (State, 25);
      State := State xor Shift_Right (State, 27);
      return State * 16#2545_F491_4F6C_DD1D#;
   end Next;

   function Int (Low, High : Integer) return Integer is
      Range_Size : constant Unsigned_64 :=
        Unsigned_64 (Integer_64 (High) - Integer_64 (Low) + 1);
   begin
      return Integer
        (Integer_64 (Low)
         + Integer_64 (Shift_Right (Next, 11) mod Range_Size));
   end Int;

   function Real return Long_Float is
     (Long_Float (Shift_Right (Next, 11)) / 2.0 ** 53);

end Test_Support;
