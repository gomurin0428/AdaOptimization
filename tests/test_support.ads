pragma Ada_2022;

--  Checks that count, and random numbers that are the same on every platform
package Test_Support is

   --  Prints Message if Condition is False. The tests go on, or stop with
   --  Test_Failed if Stop_At_Failure is set.
   procedure Check (Condition : Boolean; Message : String);

   Stop_At_Failure : Boolean := False;
   Test_Failed     : exception;

   --  A line about the checks since the last one
   procedure Report (Group : String);

   function Failures return Natural;

   procedure Seed (Value : Positive);

   function Int (Low, High : Integer) return Integer
   with Pre => Low <= High, Post => Int'Result in Low .. High;

   function Chance (Percent : Natural) return Boolean is
     (Int (1, 100) <= Percent);

   --  From 0.0 to 1.0
   function Real return Long_Float
   with Post => Real'Result in 0.0 .. 1.0;

end Test_Support;
