pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Interfaces;
with Interfaces.C;
with System;

--  The C API (ada_optimization.h): the thin layer outside SPARK. It checks
--  pointers for null, sizes, and every number for being finite and in range,
--  copies the problem into memory that the caller supplies, calls the proved
--  solvers, and copies the answer out. Nothing is allocated here either, and
--  no exception leaves a function.
--
--  What only the caller can ensure is that the arrays are as long as the
--  header says and that the memory is not in use by another call.
package Optimization_C
  with SPARK_Mode => Off
is
   use Interfaces;

   subtype Pointer is System.Address;
   subtype Size is Interfaces.C.size_t;

   --  What a function returns
   type Result_Code is new Integer_32;
   Success             : constant Result_Code := 0;
   Null_Pointer        : constant Result_Code := 1;
   Invalid_Size        : constant Result_Code := 2;
   Invalid_Value       : constant Result_Code := 3;
   Workspace_Too_Small : constant Result_Code := 4;
   Internal_Error      : constant Result_Code := 5;

   type C_Tolerances is record
      Primal, Rounding, Gap : Long_Float;
   end record
   with Convention => C;

   type C_Problem is record
      Num_Vars, Num_Rows : Integer_32;
      Sense              : Integer_32;
      Reserved           : Integer_32;
      Cost               : Pointer;
      Lower, Upper       : Pointer;
      A                  : Pointer;
      Row_Min, Row_Max   : Pointer;
   end record
   with Convention => C;

   type C_Solution is record
      Status       : Integer_32;
      Iterations   : Integer_32;
      Can_Continue : Integer_32;
      Reserved     : Integer_32;
      Objective    : Long_Float;
      Dual_Bound   : Long_Float;
      X            : Pointer;
      Row_Dual     : Pointer;
      Farkas       : Pointer;
      Ray          : Pointer;
   end record
   with Convention => C;

   type C_Mixed_Solution is record
      Status       : Integer_32;
      Nodes        : Integer_32;
      Iterations   : Integer_32;
      Can_Continue : Integer_32;
      Objective    : Long_Float;
      Dual_Bound   : Long_Float;
      X            : Pointer;
      Ray          : Pointer;
   end record
   with Convention => C;

   type C_Assignment is record
      Num_Rows, Num_Cols : Integer_32;
      Cost               : Pointer;
      Total              : Integer_64;
      Col_Of, Row_Of     : Pointer;
      Row_Price          : Pointer;
      Col_Price          : Pointer;
   end record
   with Convention => C;

   type C_Network is record
      Num_Nodes, Num_Arcs : Integer_32;
      Supply              : Pointer;
      From, To            : Pointer;
      Capacity, Cost      : Pointer;
   end record
   with Convention => C;

   type C_Flow_Solution is record
      Status       : Integer_32;
      Iterations   : Integer_32;
      Can_Continue : Integer_32;
      Reserved     : Integer_32;
      Total        : Integer_64;
      Flow         : Pointer;
      Potential    : Pointer;
      Cut          : Pointer;
   end record
   with Convention => C;

   type C_Transportation is record
      Num_Sources, Num_Destinations  : Integer_32;
      Cost, Supply, Demand           : Pointer;
      Status                         : Integer_32;
      Iterations                     : Integer_32;
      Can_Continue                   : Integer_32;
      Reserved                       : Integer_32;
      Total                          : Integer_64;
      Shipped                        : Pointer;
      Source_Price, Destination_Price : Pointer;
   end record
   with Convention => C;

   type Tolerances_Access is access constant C_Tolerances with Convention => C;
   type Problem_Access is access constant C_Problem with Convention => C;
   type Solution_Access is access all C_Solution with Convention => C;
   type Mixed_Solution_Access is access all C_Mixed_Solution
   with Convention => C;
   type Assignment_Access is access all C_Assignment with Convention => C;
   type Network_Access is access constant C_Network with Convention => C;
   type Flow_Solution_Access is access all C_Flow_Solution
   with Convention => C;
   type Transportation_Access is access all C_Transportation
   with Convention => C;
   type Flag_Access is access all Integer_32 with Convention => C;

   function Version return Integer_32
   with Export, Convention => C, External_Name => "adaopt_version";

   ---------------------
   -- Linear programs --
   ---------------------

   function LP_Workspace_Size
     (Num_Vars, Num_Rows : Integer_32) return Size
   with
     Export, Convention => C, External_Name => "adaopt_lp_workspace_size";

   function LP_Solve
     (Problem        : Problem_Access;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_lp_solve";

   function LP_Continue
     (Problem        : Problem_Access;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_lp_continue";

   function LP_Certify
     (Problem        : Problem_Access;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_lp_certify";

   function LP_Verify
     (Problem        : Problem_Access;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_lp_verify";

   ------------------------
   -- Quadratic programs --
   ------------------------

   function QP_Workspace_Size
     (Num_Vars, Num_Rows : Integer_32) return Size
   with
     Export, Convention => C, External_Name => "adaopt_qp_workspace_size";

   function QP_Solve
     (Problem        : Problem_Access;
      Q              : Pointer;
      Warm_Start     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_qp_solve";

   function QP_Continue
     (Problem        : Problem_Access;
      Q              : Pointer;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_qp_continue";

   function QP_Certify
     (Problem        : Problem_Access;
      Q              : Pointer;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_qp_certify";

   function QP_Verify
     (Problem        : Problem_Access;
      Q              : Pointer;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_qp_verify";

   ----------------------------
   -- Mixed-integer programs --
   ----------------------------

   function MIP_Workspace_Size
     (Num_Vars, Num_Rows, Max_Nodes : Integer_32) return Size
   with
     Export, Convention => C, External_Name => "adaopt_mip_workspace_size";

   function MIP_Solve
     (Problem        : Problem_Access;
      Is_Integer     : Pointer;
      Max_Nodes      : Integer_32;
      Max_Solves     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Mixed_Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_mip_solve";

   function MIP_Continue
     (Problem        : Problem_Access;
      Is_Integer     : Pointer;
      Max_Nodes      : Integer_32;
      Max_Solves     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Mixed_Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_mip_continue";

   -----------------
   -- Assignments --
   -----------------

   function Assignment_Workspace_Size
     (Num_Rows, Num_Cols : Integer_32) return Size
   with
     Export, Convention => C,
     External_Name => "adaopt_assignment_workspace_size";

   function Assignment_Solve
     (Problem        : Assignment_Access;
      Workspace      : Pointer;
      Workspace_Size : Size) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_assignment_solve";

   -------------------
   -- Network flows --
   -------------------

   function Flow_Workspace_Size
     (Num_Nodes, Num_Arcs : Integer_32) return Size
   with
     Export, Convention => C, External_Name => "adaopt_flow_workspace_size";

   function Flow_Solve
     (Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_flow_solve";

   function Flow_Continue
     (Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_flow_continue";

   function Flow_Verify
     (Network        : Network_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Flow_Solution_Access;
      Verified       : Flag_Access) return Result_Code
   with Export, Convention => C, External_Name => "adaopt_flow_verify";

   function Transportation_Workspace_Size
     (Num_Sources, Num_Destinations : Integer_32) return Size
   with
     Export, Convention => C,
     External_Name => "adaopt_transportation_workspace_size";

   function Transportation_Solve
     (Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   with
     Export, Convention => C, External_Name => "adaopt_transportation_solve";

   function Transportation_Continue
     (Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   with
     Export, Convention => C,
     External_Name => "adaopt_transportation_continue";

end Optimization_C;
