pragma Ada_2022;

with Interfaces.C;

--  GNAT can make a library that starts by itself, but its Ada runtime then
--  takes over the signals SIGILL, SIGABRT, SIGBUS, SIGFPE and SIGSEGV of the
--  whole process, and the alternate signal stack of the thread. .NET, for one,
--  needs them. Nothing here does: the checks for null are explicit, and the
--  solvers are proved to raise no exception. So this starts the runtime
--  before the library does, and without the signals. The runtime counts how
--  often it is started, and does nothing but the first time.
--
--  pragma Interrupt_State would be no way out. It brings in Ada's tasking,
--  which starts a thread and blocks most signals, SIGTERM among them, in the
--  thread that loads the library and in every program that it starts later.
package body Optimization_C_Loading
  with SPARK_Mode => Off
is
   procedure Start_Runtime (Install_Handlers : Interfaces.C.int)
   with
     Import, Convention => C, External_Name => "__gnat_runtime_initialize";

   procedure Stop_Runtime
   with Import, Convention => C, External_Name => "__gnat_runtime_finalize";

   --  GNAT's binder makes these two for the library "adaoptimization".
   procedure Start_Library
   with Import, Convention => C, External_Name => "adaoptimizationinit";

   procedure Stop_Library
   with Import, Convention => C, External_Name => "adaoptimizationfinal";

   procedure Start is
   begin
      Start_Runtime (Install_Handlers => 0);
      Start_Library;
   end Start;

   procedure Stop is
   begin
      Stop_Library;
      Stop_Runtime;
   end Stop;
end Optimization_C_Loading;
