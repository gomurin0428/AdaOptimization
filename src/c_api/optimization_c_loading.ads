pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  What the system runs when it loads and unloads the shared library. Only
--  optimization_c.gpr uses this.
package Optimization_C_Loading
  with SPARK_Mode => Off
is
   procedure Start;
   pragma Linker_Constructor (Start);

   procedure Stop;
   pragma Linker_Destructor (Stop);
end Optimization_C_Loading;
