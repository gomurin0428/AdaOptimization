pragma Ada_2022;

with Optimization.Certificates;
with Optimization.Flow;
with Optimization.LP;
with Optimization.MIP;
with Optimization.QP;
with Optimization.Types;
with System.Storage_Elements;

package body Optimization_C
  with SPARK_Mode => Off
is
   use Optimization;
   use Optimization.Types;
   use System;
   use System.Storage_Elements;
   use type Interfaces.C.size_t;

   --  The records that are placed in a workspace below set themselves to
   --  their initial values there, which is what they are for.
   pragma Warnings (Off, "default initialization of * may modify *");
   pragma Warnings (Off, "use pragma Import for * to suppress *");

   --  Values from C can be NaN or infinite. Copy_In looks for them, so
   --  reading one must not raise an exception, whatever the switches are.
   pragma Validity_Checks (Off);

   API_Version : constant := 2;  --  ADAOPT_API_VERSION in the header

   ---------------------------------
   -- The program that loads this --
   ---------------------------------

   --  The size of a workspace could wrap around in 32 bits.
   pragma Compile_Time_Error
     (Standard'Address_Size /= 64, "the C API is for 64-bit systems");

   --  A library has to leave its host alone (see Optimization_C_Loading). On
   --  Windows, GNAT's runtime would expand the wildcards of the command line
   --  when it starts.
   Do_Argv_Expansion : constant Interfaces.C.int := 0
   with
     Export, Convention => C, External_Name => "__gnat_do_argv_expansion";

   ----------------
   -- Workspaces --
   ----------------

   --  A workspace is used from the next address of this alignment on.
   Alignment : constant := 16;

   function Aligned (Memory : Pointer) return Pointer is
     (To_Address
        ((To_Integer (Memory) + Alignment - 1) / Alignment * Alignment));

   function With_Alignment (Bytes : Storage_Count) return Size is
     (Size (Bytes) + Alignment - 1);

   function Is_Dimension (Value : Integer_32) return Boolean is
     (Value in 0 .. Max_Dimension);

   function Is_Index (Value : Integer_32) return Boolean is
     (Value in 1 .. Max_Dimension);

   --  This lies in front of what a call leaves in a workspace if the next one
   --  can go on from there. Memory of the same size, but with anything else in
   --  it, could make a solver write where it should not: two hash values of
   --  what is there tell whether it has changed since.
   type Workspace_Mark is record
      Seal             : Unsigned_64;  --  of the solver
      Size_1, Size_2   : Integer_32;
      Hash, Other_Hash : Unsigned_64;
   end record
   with Convention => C, Size => 256;

   Mark_Size : constant := 32;

   type C_Words is array (Storage_Count range <>) of Unsigned_64
   with Convention => C;

   --  A word that changes alone always changes both hash values, since each
   --  step can be undone. Changes in several words would have to be made for
   --  the purpose to go unnoticed.
   function Mark_Of
     (Seal           : Unsigned_64;
      Place          : Pointer;
      Bytes          : Storage_Count;
      Size_1, Size_2 : Dimension;
      Size_3         : Dimension := 0) return Workspace_Mark
   is
      Factor       : constant Unsigned_64 := 16#9E37_79B9_7F4A_7C15#;
      Other_Factor : constant Unsigned_64 := 16#C4CE_B9FE_1A85_EC53#;
      Words        : C_Words (1 .. Bytes / 8) with Import, Address => Place;
      Rest         : Storage_Array (1 .. Bytes mod 8)
      with Import, Address => Place + Bytes / 8 * 8;
      Mark         : Workspace_Mark :=
        (Seal => Seal, Size_1 => Integer_32 (Size_1),
         Size_2 => Integer_32 (Size_2),
         Hash | Other_Hash => Unsigned_64 (Size_3));

      procedure Add (Word : Unsigned_64) is
      begin
         Mark.Hash :=
           Rotate_Left (Mark.Hash + Word * Factor, 31) * Other_Factor + 1;
         Mark.Other_Hash :=
           Rotate_Left (Mark.Other_Hash + Word * Other_Factor, 29) * Factor
           + 1;
      end Add;
   begin
      for Word of Words loop
         Add (Word);
      end loop;
      for Byte of Rest loop
         Add (Unsigned_64 (Byte));
      end loop;
      return Mark;
   end Mark_Of;

   ---------------
   -- Reading C --
   ---------------

   type C_Floats is array (Positive range <>) of Long_Float
   with Convention => C;
   type C_Integers is array (Positive range <>) of Integer_32
   with Convention => C;
   type C_Longs is array (Positive range <>) of Integer_64
   with Convention => C;

   --  Where row I of a matrix with this many columns of eight bytes starts
   function Row_Start (From : Pointer; I : Positive; Cols : Natural)
      return Pointer
   is
     (From + Storage_Offset (I - 1) * Storage_Offset (Cols) * 8);

   --  Good becomes False on a NaN or a value out of range.

   procedure Copy_In
     (From : Pointer; To : out Coeff_Vector; Good : in out Boolean)
   is
      Source : C_Floats (To'Range) with Import, Address => From;
   begin
      for J in To'Range loop
         if Source (J) in Coeff_Float then
            To (J) := Source (J);
         else
            To (J) := 0.0;
            Good := False;
         end if;
      end loop;
   end Copy_In;

   procedure Copy_In
     (From : Pointer; To : out Matrix; Good : in out Boolean)
   is
      Cols : constant Natural := To'Length (2);
   begin
      for I in To'Range (1) loop
         declare
            Source : C_Floats (1 .. Cols)
            with Import, Address => Row_Start (From, I, Cols);
         begin
            for J in 1 .. Cols loop
               if Source (J) in Coeff_Float then
                  To (I, J) := Source (J);
               else
                  To (I, J) := 0.0;
                  Good := False;
               end if;
            end loop;
         end;
      end loop;
   end Copy_In;

   --  A null pointer means Default for every bound, and anything beyond
   --  Infinity_Bound in size, such as an infinity, an absent bound.
   procedure Copy_In
     (From    : Pointer;
      Default : Bound_Float;
      To      : out Bound_Vector;
      Good    : in out Boolean)
   is
   begin
      if From = Null_Address then
         To := [others => Default];
         return;
      end if;
      declare
         Source : C_Floats (To'Range) with Import, Address => From;
      begin
         for J in To'Range loop
            if Source (J) in Bound_Float then
               To (J) := Source (J);
            elsif Source (J) > Infinity_Bound then
               To (J) := Infinity_Bound;
            elsif Source (J) < -Infinity_Bound then
               To (J) := -Infinity_Bound;
            else
               To (J) := 0.0;
               Good := False;
            end if;
         end loop;
      end;
   end Copy_In;

   procedure Copy_In
     (From : Long_Float; To : out Finite_Float; Good : in out Boolean) is
   begin
      if From in Finite_Float then
         To := From;
      else
         To := 0.0;
         Good := False;
      end if;
   end Copy_In;

   --  A null pointer means zeros.
   procedure Copy_In (From : Pointer; To : out Vector; Good : in out Boolean)
   is
   begin
      if From = Null_Address then
         To := [others => 0.0];
         return;
      end if;
      declare
         Source : C_Floats (To'Range) with Import, Address => From;
      begin
         for J in To'Range loop
            if Source (J) in Finite_Float then
               To (J) := Source (J);
            else
               To (J) := 0.0;
               Good := False;
            end if;
         end loop;
      end;
   end Copy_In;

   --  Zeros and ones
   procedure Copy_In
     (From : Pointer; To : out Flag_Vector; Good : in out Boolean)
   is
      Source : C_Integers (To'Range) with Import, Address => From;
   begin
      for J in To'Range loop
         To (J) := Source (J) = 1;
         Good := Good and then Source (J) in 0 .. 1;
      end loop;
   end Copy_In;

   function Tolerance_Of
     (Tolerances : Tolerances_Access; Good : in out Boolean)
      return Types.Tolerances
   is
   begin
      if Tolerances = null then
         return Default_Tolerances;
      elsif Tolerances.Primal in Tolerance_Value
        and then Tolerances.Rounding in Tolerance_Value
        and then Tolerances.Gap in Tolerance_Value
      then
         return (Tolerances.Primal, Tolerances.Rounding, Tolerances.Gap);
      else
         Good := False;
         return Default_Tolerances;
      end if;
   end Tolerance_Of;

   --  The pointers that must not be null are not, and the sizes are possible.
   function Check (Problem : Problem_Access) return Result_Code is
     (if Problem = null then Null_Pointer
      elsif not Is_Index (Problem.Num_Vars)
        or else not Is_Dimension (Problem.Num_Rows)
      then Invalid_Size
      elsif Problem.Cost = Null_Address
        or else (Problem.Num_Rows > 0 and then Problem.A = Null_Address)
      then Null_Pointer
      elsif Problem.Sense not in 0 .. 1 or else Problem.Reserved /= 0
      then Invalid_Value
      else Success);

   procedure Copy_In
     (Problem : C_Problem;
      Model   : in out Dense_Problem;
      Good    : in out Boolean)
   is
   begin
      Model.Sense := (if Problem.Sense = 0 then Minimize else Maximize);
      Copy_In (Problem.Cost, Model.Cost, Good);
      Copy_In (Problem.Lower, 0.0, Model.Lower, Good);
      Copy_In (Problem.Upper, Infinity_Bound, Model.Upper, Good);
      Copy_In (Problem.A, Model.A, Good);
      Copy_In (Problem.Row_Min, -Infinity_Bound, Model.Row_Min, Good);
      Copy_In (Problem.Row_Max, Infinity_Bound, Model.Row_Max, Good);
   end Copy_In;

   --  What is to be done with a problem and its solution
   type Job is (Solve_It, Continue_It, Certify_It, Verify_It);
   subtype Search_Job is Job range Solve_It .. Continue_It;

   --  The parts of a solution that the job reads. All others stay zero: they
   --  may be memory that nobody has written yet.
   procedure Copy_In
     (What     : Job;
      Solution : C_Solution;
      Answer   : in out Types.Solution;
      Good     : in out Boolean)
   is
   begin
      case What is
         when Search_Job =>
            null;
         when Certify_It =>
            Copy_In (Solution.X, Answer.X, Good);
            Copy_In (Solution.Row_Dual, Answer.Row_Dual, Good);
         when Verify_It  =>
            case Solution.Status is
               when Solve_Status'Pos (Optimal_Verified)    =>
                  Copy_In (Solution.X, Answer.X, Good);
                  Copy_In (Solution.Row_Dual, Answer.Row_Dual, Good);
                  Copy_In (Solution.Objective, Answer.Objective, Good);
                  Copy_In (Solution.Dual_Bound, Answer.Dual_Bound, Good);
               when Solve_Status'Pos (Feasible_Suboptimal) =>
                  Copy_In (Solution.X, Answer.X, Good);
                  Copy_In (Solution.Objective, Answer.Objective, Good);
               when Solve_Status'Pos (Infeasible_Verified) =>
                  Copy_In (Solution.Farkas, Answer.Farkas, Good);
               when Solve_Status'Pos (Unbounded_Verified)  =>
                  Copy_In (Solution.X, Answer.X, Good);
                  Copy_In (Solution.Ray, Answer.Ray, Good);
               when Solve_Status'Pos (Nonconvex_Objective) =>
                  Copy_In (Solution.Ray, Answer.Ray, Good);
               when others                                 =>
                  null;
            end case;
      end case;
   end Copy_In;

   ---------------
   -- Writing C --
   ---------------

   --  A null pointer means that the caller does not want these numbers.

   procedure Copy_Out (From : Vector; To : Pointer) is
   begin
      if To /= Null_Address then
         declare
            Target : C_Floats (From'Range) with Import, Address => To;
         begin
            for J in From'Range loop
               Target (J) := From (J);
            end loop;
         end;
      end if;
   end Copy_Out;

   procedure Copy_Out
     (Answer     : Types.Solution;
      Is_Stopped : Boolean;
      Solution   : in out C_Solution)
   is
   begin
      Solution.Status := Solve_Status'Pos (Answer.Status);
      Solution.Iterations := Integer_32 (Answer.Iterations);
      Solution.Can_Continue := Boolean'Pos (Is_Stopped);
      Solution.Reserved := 0;
      Solution.Objective := Answer.Objective;
      Solution.Dual_Bound := Answer.Dual_Bound;
      Copy_Out (Answer.X, Solution.X);
      Copy_Out (Answer.Row_Dual, Solution.Row_Dual);
      Copy_Out (Answer.Farkas, Solution.Farkas);
      Copy_Out (Answer.Ray, Solution.Ray);
   end Copy_Out;

   function Version return Integer_32 is (API_Version);

   --  Each function that C calls leaves the work to another one, Run_...,
   --  and only turns an exception into a result code. Using a bad pointer is
   --  an exception too on Windows. But GNAT's runtime can miss the handler of
   --  the very function that used it, and a program built with MinGW would
   --  hang then.

   ---------------------
   -- Linear programs --
   ---------------------

   type LP_Memory (Num_Vars : Index; Num_Rows : Dimension) is record
      Model  : Dense_Problem (Num_Vars, Num_Rows);
      Work   : LP.Workspace (Num_Vars, Num_Rows);
      Answer : Types.Solution (Num_Vars, Num_Rows);
   end record;

   LP_Seal : constant Unsigned_64 := 16#4C50_4164_614F_7074#;

   function LP_Bytes
     (Num_Vars : Index; Num_Rows : Dimension) return Storage_Count
   is
      subtype Sized is LP_Memory (Num_Vars, Num_Rows);
   begin
      return Sized'Max_Size_In_Storage_Elements;
   end LP_Bytes;

   function LP_Workspace_Size
     (Num_Vars, Num_Rows : Integer_32) return Size
   is
   begin
      if not Is_Index (Num_Vars) or else not Is_Dimension (Num_Rows) then
         return 0;
      end if;
      return With_Alignment
        (Mark_Size + LP_Bytes (Integer (Num_Vars), Integer (Num_Rows)));
   exception
      when others =>
         return 0;
   end LP_Workspace_Size;

   procedure Run_In_Memory
     (What           : Job;
      Problem        : C_Problem;
      Max_Iterations : Natural;
      Tolerance      : Types.Tolerances;
      Memory         : in out LP_Memory;
      Solution       : in out C_Solution;
      Good           : in out Boolean;
      Is_Verified    : in out Boolean)
   is
   begin
      Copy_In (Problem, Memory.Model, Good);
      Copy_In (What, Solution, Memory.Answer, Good);
      if not Good then
         return;
      end if;

      case What is
         when Search_Job =>
            --  With memory that no call has left behind, these are the same.
            if What = Solve_It then
               LP.Solve
                 (Memory.Model, Memory.Work, Memory.Answer, Max_Iterations,
                  Tolerance);
            else
               LP.Continue
                 (Memory.Model, Memory.Work, Memory.Answer, Max_Iterations,
                  Tolerance);
            end if;
            Copy_Out (Memory.Answer, LP.Is_Stopped (Memory.Work), Solution);

         when Certify_It =>
            if Is_Valid (Memory.Model) then
               Certificates.Certify (Memory.Model, Memory.Answer, Tolerance);
            else
               Memory.Answer.Status := Invalid_Model;
            end if;
            Copy_Out (Memory.Answer, False, Solution);

         when Verify_It =>
            if Is_Valid (Memory.Model) then
               case Solution.Status is
                  when Solve_Status'Pos (Optimal_Verified)    =>
                     Is_Verified := Certificates.Verify_LP_Optimal
                       (Memory.Model, Memory.Answer, Tolerance);
                  when Solve_Status'Pos (Feasible_Suboptimal) =>
                     Is_Verified :=
                       Certificates.Verify_Feasible
                         (Memory.Model, Memory.Answer.X, Tolerance.Primal)
                       and then
                       Certificates.Verify_Objective
                         (Memory.Model, Memory.Answer.X,
                          Memory.Answer.Objective, Tolerance.Gap);
                  when Solve_Status'Pos (Infeasible_Verified) =>
                     Is_Verified := Certificates.Verify_Infeasible
                       (Memory.Model, Memory.Answer, Tolerance);
                  when Solve_Status'Pos (Unbounded_Verified)  =>
                     Is_Verified := Certificates.Verify_Unbounded
                       (Memory.Model, Memory.Answer, Tolerance);
                  when others                                 =>
                     null;
               end case;
            end if;
      end case;
   end Run_In_Memory;

   function Run_LP
     (What           : Job;
      Problem        : Problem_Access;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   with No_Inline;

   --  Verified is null unless What is Verify_It.
   function Run_LP
     (What           : Job;
      Problem        : Problem_Access;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   is
      Code        : constant Result_Code := Check (Problem);
      Good        : Boolean := True;
      Is_Verified : Boolean := False;
   begin
      if What = Verify_It then
         if Verified = null then
            return Null_Pointer;
         end if;
         Verified.all := 0;
      end if;
      if Code /= Success then
         return Code;
      elsif Workspace = Null_Address or else Solution = null then
         return Null_Pointer;
      elsif Max_Iterations < 0 then
         return Invalid_Value;
      elsif Workspace_Size
              < LP_Workspace_Size (Problem.Num_Vars, Problem.Num_Rows)
      then
         return Workspace_Too_Small;
      end if;
      declare
         Tolerance : constant Types.Tolerances :=
           Tolerance_Of (Tolerances, Good);
         N         : constant Index := Integer (Problem.Num_Vars);
         M         : constant Dimension := Integer (Problem.Num_Rows);
         Start     : constant Pointer := Aligned (Workspace);
         Mark      : Workspace_Mark with Import, Address => Start;
         Place     : constant Pointer := Start + Mark_Size;
         Goes_On   : constant Boolean :=
           What = Continue_It
           and then Mark = Mark_Of (LP_Seal, Place, LP_Bytes (N, M), N, M);
      begin
         --  Until this call has ended well
         Mark.Seal := 0;
         if Goes_On then
            declare
               Memory : LP_Memory (N, M) with Import, Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Natural (Max_Iterations), Tolerance,
                  Memory, Solution.all, Good, Is_Verified);
            end;
         else
            declare
               Memory : LP_Memory (N, M) with Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Natural (Max_Iterations), Tolerance,
                  Memory, Solution.all, Good, Is_Verified);
            end;
         end if;
         if not Good then
            return Invalid_Value;
         end if;
         if What = Verify_It then
            Verified.all := Boolean'Pos (Is_Verified);
         elsif Solution.Can_Continue = 1 then
            Mark := Mark_Of (LP_Seal, Place, LP_Bytes (N, M), N, M);
         end if;
         return Success;
      end;
   end Run_LP;

   function LP_Solve
     (Problem        : Problem_Access;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   is
   begin
      return Run_LP
        (Solve_It, Problem, Max_Iterations, Tolerances, Workspace,
         Workspace_Size, Solution, null);
   exception
      when others =>
         return Internal_Error;
   end LP_Solve;

   function LP_Continue
     (Problem        : Problem_Access;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   is
   begin
      return Run_LP
        (Continue_It, Problem, Max_Iterations, Tolerances, Workspace,
         Workspace_Size, Solution, null);
   exception
      when others =>
         return Internal_Error;
   end LP_Continue;

   function LP_Certify
     (Problem        : Problem_Access;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   is
   begin
      return Run_LP
        (Certify_It, Problem, 0, Tolerances, Workspace, Workspace_Size,
         Solution, null);
   exception
      when others =>
         return Internal_Error;
   end LP_Certify;

   function LP_Verify
     (Problem        : Problem_Access;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   is
   begin
      return Run_LP
        (Verify_It, Problem, 0, Tolerances, Workspace, Workspace_Size,
         Solution, Verified);
   exception
      when others =>
         return Internal_Error;
   end LP_Verify;

   ------------------------
   -- Quadratic programs --
   ------------------------

   type QP_Memory (Num_Vars : Index; Num_Rows : Dimension) is record
      Model  : Quadratic_Problem (Num_Vars, Num_Rows);
      Work   : QP.Workspace (Num_Vars, Num_Rows);
      Answer : Types.Solution (Num_Vars, Num_Rows);
   end record;

   QP_Seal : constant Unsigned_64 := 16#5150_4164_614F_7074#;

   function QP_Bytes
     (Num_Vars : Index; Num_Rows : Dimension) return Storage_Count
   is
      subtype Sized is QP_Memory (Num_Vars, Num_Rows);
   begin
      return Sized'Max_Size_In_Storage_Elements;
   end QP_Bytes;

   function QP_Workspace_Size
     (Num_Vars, Num_Rows : Integer_32) return Size
   is
   begin
      if not Is_Index (Num_Vars) or else not Is_Dimension (Num_Rows) then
         return 0;
      end if;
      return With_Alignment
        (Mark_Size + QP_Bytes (Integer (Num_Vars), Integer (Num_Rows)));
   exception
      when others =>
         return 0;
   end QP_Workspace_Size;

   procedure Run_In_Memory
     (What           : Job;
      Problem        : C_Problem;
      Q              : Pointer;
      Max_Iterations : Natural;
      Tolerance      : Types.Tolerances;
      Memory         : in out QP_Memory;
      Solution       : in out C_Solution;
      Good           : in out Boolean;
      Is_Verified    : in out Boolean)
   is
   begin
      Copy_In (Problem, Memory.Model.Linear, Good);
      Copy_In (Q, Memory.Model.Q, Good);
      Copy_In (What, Solution, Memory.Answer, Good);
      if not Good then
         return;
      end if;

      case What is
         when Search_Job =>
            --  With memory that no call has left behind, both are QP.Solve.
            if What = Solve_It then
               QP.Solve_Again
                 (Memory.Model, Memory.Work, Memory.Answer, Max_Iterations,
                  Tolerance);
            else
               QP.Continue
                 (Memory.Model, Memory.Work, Memory.Answer, Max_Iterations,
                  Tolerance);
            end if;
            Copy_Out (Memory.Answer, QP.Is_Stopped (Memory.Work), Solution);

         when Certify_It =>
            if Is_Valid (Memory.Model) then
               Certificates.Certify (Memory.Model, Memory.Answer, Tolerance);
            else
               Memory.Answer.Status := Invalid_Model;
            end if;
            Copy_Out (Memory.Answer, False, Solution);

         when Verify_It =>
            if Is_Valid (Memory.Model) then
               case Solution.Status is
                  when Solve_Status'Pos (Optimal_Verified)    =>
                     Is_Verified := Certificates.Verify_QP_Optimal
                       (Memory.Model, Memory.Answer, Tolerance);
                  when Solve_Status'Pos (Feasible_Suboptimal) =>
                     Is_Verified :=
                       Certificates.Verify_Feasible
                         (Memory.Model.Linear, Memory.Answer.X,
                          Tolerance.Primal)
                       and then
                       Certificates.Verify_Objective
                         (Memory.Model, Memory.Answer.X,
                          Memory.Answer.Objective, Tolerance.Gap);
                  when Solve_Status'Pos (Infeasible_Verified) =>
                     Is_Verified := Certificates.Verify_Infeasible
                       (Memory.Model.Linear, Memory.Answer, Tolerance);
                  when Solve_Status'Pos (Unbounded_Verified)  =>
                     Is_Verified := Certificates.Verify_Unbounded
                       (Memory.Model, Memory.Answer.X, Memory.Answer.Ray,
                        Tolerance);
                  when Solve_Status'Pos (Nonconvex_Objective) =>
                     Is_Verified := Certificates.Verify_Nonconvex
                       (Memory.Model, Memory.Answer.Ray);
                  when others                                 =>
                     null;
               end case;
            end if;
      end case;
   end Run_In_Memory;

   function Run_QP
     (What           : Job;
      Problem        : Problem_Access;
      Q              : Pointer;
      Warm_Start     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   with No_Inline;

   --  Verified is null unless What is Verify_It.
   function Run_QP
     (What           : Job;
      Problem        : Problem_Access;
      Q              : Pointer;
      Warm_Start     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   is
      Code        : constant Result_Code := Check (Problem);
      Good        : Boolean := True;
      Is_Verified : Boolean := False;
   begin
      if What = Verify_It then
         if Verified = null then
            return Null_Pointer;
         end if;
         Verified.all := 0;
      end if;
      if Code /= Success then
         return Code;
      elsif Q = Null_Address or else Workspace = Null_Address
        or else Solution = null
      then
         return Null_Pointer;
      elsif Max_Iterations < 0 or else Warm_Start not in 0 .. 1 then
         return Invalid_Value;
      elsif Workspace_Size
              < QP_Workspace_Size (Problem.Num_Vars, Problem.Num_Rows)
      then
         return Workspace_Too_Small;
      end if;
      declare
         Tolerance : constant Types.Tolerances :=
           Tolerance_Of (Tolerances, Good);
         N         : constant Index := Integer (Problem.Num_Vars);
         M         : constant Dimension := Integer (Problem.Num_Rows);
         Start     : constant Pointer := Aligned (Workspace);
         Mark      : Workspace_Mark with Import, Address => Start;
         Place     : constant Pointer := Start + Mark_Size;
         Goes_On   : constant Boolean :=
           (Warm_Start = 1 or else What = Continue_It)
           and then Mark = Mark_Of (QP_Seal, Place, QP_Bytes (N, M), N, M);
      begin
         --  Until this call has ended well
         Mark.Seal := 0;
         if Goes_On then
            declare
               Memory : QP_Memory (N, M) with Import, Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Q, Natural (Max_Iterations), Tolerance,
                  Memory, Solution.all, Good, Is_Verified);
            end;
         else
            declare
               Memory : QP_Memory (N, M) with Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Q, Natural (Max_Iterations), Tolerance,
                  Memory, Solution.all, Good, Is_Verified);
            end;
         end if;
         if not Good then
            return Invalid_Value;
         end if;
         if What in Search_Job then
            Mark := Mark_Of (QP_Seal, Place, QP_Bytes (N, M), N, M);
         elsif What = Verify_It then
            Verified.all := Boolean'Pos (Is_Verified);
         end if;
         return Success;
      end;
   end Run_QP;

   function QP_Solve
     (Problem        : Problem_Access;
      Q              : Pointer;
      Warm_Start     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   is
   begin
      return Run_QP
        (Solve_It, Problem, Q, Warm_Start, Max_Iterations, Tolerances,
         Workspace, Workspace_Size, Solution, null);
   exception
      when others =>
         return Internal_Error;
   end QP_Solve;

   function QP_Continue
     (Problem        : Problem_Access;
      Q              : Pointer;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   is
   begin
      return Run_QP
        (Continue_It, Problem, Q, 0, Max_Iterations, Tolerances, Workspace,
         Workspace_Size, Solution, null);
   exception
      when others =>
         return Internal_Error;
   end QP_Continue;

   function QP_Certify
     (Problem        : Problem_Access;
      Q              : Pointer;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access) return Result_Code
   is
   begin
      return Run_QP
        (Certify_It, Problem, Q, 0, 0, Tolerances, Workspace, Workspace_Size,
         Solution, null);
   exception
      when others =>
         return Internal_Error;
   end QP_Certify;

   function QP_Verify
     (Problem        : Problem_Access;
      Q              : Pointer;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Solution_Access;
      Verified       : Flag_Access) return Result_Code
   is
   begin
      return Run_QP
        (Verify_It, Problem, Q, 0, 0, Tolerances, Workspace, Workspace_Size,
         Solution, Verified);
   exception
      when others =>
         return Internal_Error;
   end QP_Verify;

   ----------------------------
   -- Mixed-integer programs --
   ----------------------------

   type MIP_Memory
     (Num_Vars : Index; Num_Rows : Dimension; Max_Nodes : Index) is
   record
      Model  : Mixed_Problem (Num_Vars, Num_Rows);
      Work   : MIP.Workspace (Num_Vars, Num_Rows, Max_Nodes);
      Answer : Mixed_Solution (Num_Vars);
   end record;

   MIP_Seal : constant Unsigned_64 := 16#4D49_4164_614F_7074#;

   function MIP_Bytes
     (Num_Vars : Index; Num_Rows : Dimension; Max_Nodes : Index)
      return Storage_Count
   is
      subtype Sized is MIP_Memory (Num_Vars, Num_Rows, Max_Nodes);
   begin
      return Sized'Max_Size_In_Storage_Elements;
   end MIP_Bytes;

   function MIP_Workspace_Size
     (Num_Vars, Num_Rows, Max_Nodes : Integer_32) return Size
   is
   begin
      if not Is_Index (Num_Vars) or else not Is_Dimension (Num_Rows)
        or else not Is_Index (Max_Nodes)
      then
         return 0;
      end if;
      return With_Alignment
        (Mark_Size
         + MIP_Bytes
             (Integer (Num_Vars), Integer (Num_Rows), Integer (Max_Nodes)));
   exception
      when others =>
         return 0;
   end MIP_Workspace_Size;

   procedure Run_In_Memory
     (What           : Search_Job;
      Problem        : C_Problem;
      Is_Integer     : Pointer;
      Max_Solves     : Natural;
      Max_Iterations : Natural;
      Tolerance      : Types.Tolerances;
      Memory         : in out MIP_Memory;
      Solution       : in out C_Mixed_Solution;
      Good           : in out Boolean)
   is
   begin
      Copy_In (Problem, Memory.Model.Linear, Good);
      Copy_In (Is_Integer, Memory.Model.Is_Integer, Good);
      if not Good then
         return;
      end if;
      if What = Solve_It then
         MIP.Solve
           (Memory.Model, Memory.Work, Memory.Answer, Max_Solves,
            Max_Iterations, Tolerance);
      else
         MIP.Continue
           (Memory.Model, Memory.Work, Memory.Answer, Max_Solves,
            Max_Iterations, Tolerance);
      end if;
      Solution.Status := Solve_Status'Pos (Memory.Answer.Status);
      Solution.Nodes := Integer_32 (Memory.Answer.Nodes);
      Solution.Iterations := Integer_32 (Memory.Answer.Iterations);
      Solution.Can_Continue := Boolean'Pos (MIP.Is_Stopped (Memory.Work));
      Solution.Objective := Memory.Answer.Objective;
      Solution.Dual_Bound := Memory.Answer.Dual_Bound;
      Copy_Out (Memory.Answer.X, Solution.X);
      Copy_Out (Memory.Answer.Ray, Solution.Ray);
   end Run_In_Memory;

   function Run_MIP
     (What           : Search_Job;
      Problem        : Problem_Access;
      Is_Integer     : Pointer;
      Max_Nodes      : Integer_32;
      Max_Solves     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Mixed_Solution_Access) return Result_Code
   with No_Inline;

   function Run_MIP
     (What           : Search_Job;
      Problem        : Problem_Access;
      Is_Integer     : Pointer;
      Max_Nodes      : Integer_32;
      Max_Solves     : Integer_32;
      Max_Iterations : Integer_32;
      Tolerances     : Tolerances_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Mixed_Solution_Access) return Result_Code
   is
      Code : constant Result_Code := Check (Problem);
      Good : Boolean := True;
   begin
      if Code /= Success then
         return Code;
      elsif Is_Integer = Null_Address or else Workspace = Null_Address
        or else Solution = null
      then
         return Null_Pointer;
      elsif not Is_Index (Max_Nodes) then
         return Invalid_Size;
      elsif Max_Solves < 0 or else Max_Iterations < 0 then
         return Invalid_Value;
      elsif Workspace_Size
              < MIP_Workspace_Size
                  (Problem.Num_Vars, Problem.Num_Rows, Max_Nodes)
      then
         return Workspace_Too_Small;
      end if;
      declare
         Tolerance : constant Types.Tolerances :=
           Tolerance_Of (Tolerances, Good);
         N         : constant Index := Integer (Problem.Num_Vars);
         M         : constant Dimension := Integer (Problem.Num_Rows);
         K         : constant Index := Integer (Max_Nodes);
         Start     : constant Pointer := Aligned (Workspace);
         Mark      : Workspace_Mark with Import, Address => Start;
         Place     : constant Pointer := Start + Mark_Size;
         Goes_On   : constant Boolean :=
           What = Continue_It
           and then
             Mark
               = Mark_Of (MIP_Seal, Place, MIP_Bytes (N, M, K), N, M, K);
      begin
         --  Until this call has ended well
         Mark.Seal := 0;
         if Goes_On then
            declare
               Memory : MIP_Memory (N, M, K) with Import, Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Is_Integer, Natural (Max_Solves),
                  Natural (Max_Iterations), Tolerance, Memory, Solution.all,
                  Good);
            end;
         else
            declare
               Memory : MIP_Memory (N, M, K) with Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Is_Integer, Natural (Max_Solves),
                  Natural (Max_Iterations), Tolerance, Memory, Solution.all,
                  Good);
            end;
         end if;
         if not Good then
            return Invalid_Value;
         end if;
         if Solution.Can_Continue = 1 then
            Mark := Mark_Of (MIP_Seal, Place, MIP_Bytes (N, M, K), N, M, K);
         end if;
         return Success;
      end;
   end Run_MIP;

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
   is
   begin
      return Run_MIP
        (Solve_It, Problem, Is_Integer, Max_Nodes, Max_Solves, Max_Iterations,
         Tolerances, Workspace, Workspace_Size, Solution);
   exception
      when others =>
         return Internal_Error;
   end MIP_Solve;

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
   is
   begin
      return Run_MIP
        (Continue_It, Problem, Is_Integer, Max_Nodes, Max_Solves,
         Max_Iterations, Tolerances, Workspace, Workspace_Size, Solution);
   exception
      when others =>
         return Internal_Error;
   end MIP_Continue;

   --------------------------
   -- Reading 64-bit costs --
   --------------------------

   procedure Copy_In
     (From : Pointer; To : out Cost_Matrix; Good : in out Boolean)
   is
      Cols : constant Natural := To'Length (2);
   begin
      for I in To'Range (1) loop
         declare
            Source : C_Longs (1 .. Cols)
            with Import, Address => Row_Start (From, I, Cols);
         begin
            for J in 1 .. Cols loop
               if Source (J) in -Max_Cost .. Max_Cost then
                  To (I, J) := Cost_Value (Source (J));
               else
                  To (I, J) := 0;
                  Good := False;
               end if;
            end loop;
         end;
      end loop;
   end Copy_In;

   --  Numbers of a range that starts at First
   generic
      type Value is range <>;
      type Values is array (Positive range <>) of Value;
      First : Value;
   procedure Copy_Longs
     (From : Pointer; To : out Values; Good : in out Boolean);

   procedure Copy_Longs
     (From : Pointer; To : out Values; Good : in out Boolean)
   is
      Source : C_Longs (To'Range) with Import, Address => From;
   begin
      for J in To'Range loop
         if Source (J)
              in Integer_64 (First) .. Integer_64 (Value'Last)
         then
            To (J) := Value (Source (J));
         else
            To (J) := First;
            Good := False;
         end if;
      end loop;
   end Copy_Longs;

   procedure Copy_In is new Copy_Longs
     (Cost_Value, Cost_Vector, Cost_Value'First);
   procedure Copy_In is new Copy_Longs
     (Supply_Value, Supply_Vector, Supply_Value'First);
   procedure Copy_In is new Copy_Longs
     (Flow_Value, Flow_Vector, Flow_Value'First);
   procedure Copy_In is new Copy_Longs
     (Potential_Value, Potential_Vector, Potential_Value'First);

   --  Indexes start at zero in C.
   procedure Copy_In
     (From : Pointer; To : out Index_Vector; Good : in out Boolean)
   is
      Source : C_Integers (To'Range) with Import, Address => From;
   begin
      for J in To'Range loop
         if Source (J) in 0 .. Max_Dimension - 1 then
            To (J) := Integer (Source (J)) + 1;
         else
            To (J) := 1;
            Good := False;
         end if;
      end loop;
   end Copy_In;

   procedure Copy_In
     (From : Pointer; To : out Node_Set; Good : in out Boolean)
   is
      Source : C_Integers (To'Range) with Import, Address => From;
   begin
      for J in To'Range loop
         To (J) := Source (J) = 1;
         Good := Good and then Source (J) in 0 .. 1;
      end loop;
   end Copy_In;

   -----------------------
   -- Writing them back --
   -----------------------

   generic
      type Value is range <>;
      type Values is array (Positive range <>) of Value;
   procedure Put_Longs (From : Values; To : Pointer);

   procedure Put_Longs (From : Values; To : Pointer) is
   begin
      if To /= Null_Address then
         declare
            Target : C_Longs (From'Range) with Import, Address => To;
         begin
            for J in From'Range loop
               Target (J) := Integer_64 (From (J));
            end loop;
         end;
      end if;
   end Put_Longs;

   procedure Copy_Out is new Put_Longs (Price_Value, Price_Vector);
   procedure Copy_Out is new Put_Longs (Flow_Value, Flow_Vector);
   procedure Copy_Out is new Put_Longs (Potential_Value, Potential_Vector);

   --  Indexes start at zero in C, and -1 stands for none.
   procedure Copy_Out (From : Match_Vector; To : Pointer) is
   begin
      if To /= Null_Address then
         declare
            Target : C_Integers (From'Range) with Import, Address => To;
         begin
            for J in From'Range loop
               Target (J) := Integer_32 (From (J)) - 1;
            end loop;
         end;
      end if;
   end Copy_Out;

   procedure Copy_Out (From : Node_Set; To : Pointer) is
   begin
      if To /= Null_Address then
         declare
            Target : C_Integers (From'Range) with Import, Address => To;
         begin
            for J in From'Range loop
               Target (J) := Boolean'Pos (From (J));
            end loop;
         end;
      end if;
   end Copy_Out;

   -----------------
   -- Assignments --
   -----------------

   type Assignment_Memory (Num_Rows, Num_Cols : Dimension) is record
      Cost   : Cost_Matrix (1 .. Num_Rows, 1 .. Num_Cols);
      Work   : Flow.Assignment_Workspace (Num_Cols);
      Answer : Types.Assignment (Num_Rows, Num_Cols);
   end record;

   function Assignment_Workspace_Size
     (Num_Rows, Num_Cols : Integer_32) return Size
   is
   begin
      if not Is_Dimension (Num_Rows) or else not Is_Dimension (Num_Cols)
        or else Num_Rows > Num_Cols
      then
         return 0;
      end if;
      declare
         subtype Sized is
           Assignment_Memory (Integer (Num_Rows), Integer (Num_Cols));
      begin
         return With_Alignment (Sized'Max_Size_In_Storage_Elements);
      end;
   exception
      when others =>
         return 0;
   end Assignment_Workspace_Size;

   function Run_Assignment
     (Problem        : Assignment_Access;
      Workspace      : Pointer;
      Workspace_Size : Size) return Result_Code
   with No_Inline;

   function Run_Assignment
     (Problem        : Assignment_Access;
      Workspace      : Pointer;
      Workspace_Size : Size) return Result_Code
   is
      Good : Boolean := True;
   begin
      if Problem = null or else Workspace = Null_Address then
         return Null_Pointer;
      elsif not Is_Dimension (Problem.Num_Rows)
        or else not Is_Dimension (Problem.Num_Cols)
        or else Problem.Num_Rows > Problem.Num_Cols
      then
         return Invalid_Size;
      elsif Problem.Num_Rows > 0 and then Problem.Cost = Null_Address then
         return Null_Pointer;
      elsif Workspace_Size
              < Assignment_Workspace_Size (Problem.Num_Rows, Problem.Num_Cols)
      then
         return Workspace_Too_Small;
      end if;
      declare
         Start  : constant Pointer := Aligned (Workspace);
         Memory : Assignment_Memory
           (Integer (Problem.Num_Rows), Integer (Problem.Num_Cols))
         with Address => Start;
      begin
         Copy_In (Problem.Cost, Memory.Cost, Good);
         if not Good then
            return Invalid_Value;
         end if;
         Flow.Solve_Assignment (Memory.Cost, Memory.Work, Memory.Answer);
         Problem.Total := Integer_64 (Memory.Answer.Total);
         Copy_Out (Memory.Answer.Col_Of, Problem.Col_Of);
         Copy_Out (Memory.Answer.Row_Of, Problem.Row_Of);
         Copy_Out (Memory.Answer.Row_Price, Problem.Row_Price);
         Copy_Out (Memory.Answer.Col_Price, Problem.Col_Price);
         return Success;
      end;
   end Run_Assignment;

   function Assignment_Solve
     (Problem        : Assignment_Access;
      Workspace      : Pointer;
      Workspace_Size : Size) return Result_Code
   is
   begin
      return Run_Assignment
        (Problem, Workspace, Workspace_Size);
   exception
      when others =>
         return Internal_Error;
   end Assignment_Solve;

   -------------------
   -- Network flows --
   -------------------

   type Flow_Memory (Num_Nodes, Num_Arcs : Dimension) is record
      Net    : Types.Network (Num_Nodes, Num_Arcs);
      Work   : Flow.Flow_Workspace (Num_Nodes, Num_Arcs);
      Answer : Types.Flow_Solution (Num_Nodes, Num_Arcs);
   end record;

   Flow_Seal : constant Unsigned_64 := 16#464C_4164_614F_7074#;

   function Flow_Bytes (Num_Nodes, Num_Arcs : Dimension) return Storage_Count
   is
      subtype Sized is Flow_Memory (Num_Nodes, Num_Arcs);
   begin
      return Sized'Max_Size_In_Storage_Elements;
   end Flow_Bytes;

   function Flow_Workspace_Size
     (Num_Nodes, Num_Arcs : Integer_32) return Size
   is
   begin
      if not Is_Dimension (Num_Nodes) or else not Is_Dimension (Num_Arcs) then
         return 0;
      end if;
      return With_Alignment
        (Mark_Size + Flow_Bytes (Integer (Num_Nodes), Integer (Num_Arcs)));
   exception
      when others =>
         return 0;
   end Flow_Workspace_Size;

   function Check (Network : Network_Access) return Result_Code is
     (if Network = null then Null_Pointer
      elsif not Is_Dimension (Network.Num_Nodes)
        or else not Is_Dimension (Network.Num_Arcs)
      then Invalid_Size
      elsif (Network.Num_Nodes > 0 and then Network.Supply = Null_Address)
        or else
        (Network.Num_Arcs > 0
         and then
         (Network.From = Null_Address or else Network.To = Null_Address
          or else Network.Capacity = Null_Address
          or else Network.Cost = Null_Address))
      then Null_Pointer
      else Success);

   procedure Copy_In
     (Network : C_Network; Net : in out Types.Network; Good : in out Boolean)
   is
   begin
      Copy_In (Network.Supply, Net.Supply, Good);
      Copy_In (Network.From, Net.From, Good);
      Copy_In (Network.To, Net.To, Good);
      Copy_In (Network.Capacity, Net.Capacity, Good);
      Copy_In (Network.Cost, Net.Cost, Good);
      Good := Good and then Is_Valid (Net);
   end Copy_In;

   procedure Run_In_Memory
     (What              : Search_Job;
      Network           : C_Network;
      Max_Augmentations : Natural;
      Memory            : in out Flow_Memory;
      Solution          : in out C_Flow_Solution;
      Good              : in out Boolean)
   is
   begin
      Copy_In (Network, Memory.Net, Good);
      if not Good then
         return;
      end if;
      if What = Solve_It then
         Flow.Solve
           (Memory.Net, Memory.Work, Memory.Answer, Max_Augmentations);
      else
         Flow.Continue
           (Memory.Net, Memory.Work, Memory.Answer, Max_Augmentations);
      end if;
      Solution.Status := Solve_Status'Pos (Memory.Answer.Status);
      Solution.Iterations := Integer_32 (Memory.Answer.Iterations);
      Solution.Can_Continue := Boolean'Pos (Flow.Is_Stopped (Memory.Work));
      Solution.Reserved := 0;
      Solution.Total := Integer_64 (Memory.Answer.Total);
      Copy_Out (Memory.Answer.Flow, Solution.Flow);
      Copy_Out (Memory.Answer.Potential, Solution.Potential);
      Copy_Out (Memory.Answer.Cut, Solution.Cut);
   end Run_In_Memory;

   function Run_Flow
     (What              : Search_Job;
      Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   with No_Inline;

   function Run_Flow
     (What              : Search_Job;
      Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   is
      Code : constant Result_Code := Check (Network);
      Good : Boolean := True;
   begin
      if Code /= Success then
         return Code;
      elsif Workspace = Null_Address or else Solution = null then
         return Null_Pointer;
      elsif Max_Augmentations < 0 then
         return Invalid_Value;
      elsif Workspace_Size
              < Flow_Workspace_Size (Network.Num_Nodes, Network.Num_Arcs)
      then
         return Workspace_Too_Small;
      end if;
      declare
         V       : constant Dimension := Integer (Network.Num_Nodes);
         A       : constant Dimension := Integer (Network.Num_Arcs);
         Start   : constant Pointer := Aligned (Workspace);
         Mark    : Workspace_Mark with Import, Address => Start;
         Place   : constant Pointer := Start + Mark_Size;
         Goes_On : constant Boolean :=
           What = Continue_It
           and then Mark = Mark_Of (Flow_Seal, Place, Flow_Bytes (V, A), V, A);
      begin
         --  Until this call has ended well
         Mark.Seal := 0;
         if Goes_On then
            declare
               Memory : Flow_Memory (V, A) with Import, Address => Place;
            begin
               Run_In_Memory
                 (What, Network.all, Natural (Max_Augmentations), Memory,
                  Solution.all, Good);
            end;
         else
            declare
               Memory : Flow_Memory (V, A) with Address => Place;
            begin
               Run_In_Memory
                 (What, Network.all, Natural (Max_Augmentations), Memory,
                  Solution.all, Good);
            end;
         end if;
         if not Good then
            return Invalid_Value;
         end if;
         if Solution.Can_Continue = 1 then
            Mark := Mark_Of (Flow_Seal, Place, Flow_Bytes (V, A), V, A);
         end if;
         return Success;
      end;
   end Run_Flow;

   function Flow_Solve
     (Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   is
   begin
      return Run_Flow
        (Solve_It, Network, Max_Augmentations, Workspace, Workspace_Size,
         Solution);
   exception
      when others =>
         return Internal_Error;
   end Flow_Solve;

   function Flow_Continue
     (Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   is
   begin
      return Run_Flow
        (Continue_It, Network, Max_Augmentations, Workspace, Workspace_Size,
         Solution);
   exception
      when others =>
         return Internal_Error;
   end Flow_Continue;

   function Run_Flow_Check
     (Network        : Network_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Flow_Solution_Access;
      Verified       : Flag_Access) return Result_Code
   with No_Inline;

   function Run_Flow_Check
     (Network        : Network_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Flow_Solution_Access;
      Verified       : Flag_Access) return Result_Code
   is
      Code        : constant Result_Code := Check (Network);
      Good        : Boolean := True;
      Is_Verified : Boolean;
   begin
      if Verified = null then
         return Null_Pointer;
      end if;
      Verified.all := 0;
      if Code /= Success then
         return Code;
      elsif Workspace = Null_Address or else Solution = null then
         return Null_Pointer;
      elsif Workspace_Size
              < Flow_Workspace_Size (Network.Num_Nodes, Network.Num_Arcs)
      then
         return Workspace_Too_Small;
      end if;
      declare
         Start  : constant Pointer := Aligned (Workspace);
         Mark   : Workspace_Mark with Import, Address => Start;
         Memory : Flow_Memory
           (Integer (Network.Num_Nodes), Integer (Network.Num_Arcs))
         with Address => Start + Mark_Size;
      begin
         Mark.Seal := 0;
         Copy_In (Network.all, Memory.Net, Good);
         if not Good then
            return Invalid_Value;
         end if;

         --  Only the parts that the status mentions have to be there.
         case Solution.Status is
            when Solve_Status'Pos (Optimal_Verified) =>
               if (Network.Num_Arcs > 0 and then Solution.Flow = Null_Address)
                 or else
                 (Network.Num_Nodes > 0
                  and then Solution.Potential = Null_Address)
               then
                  return Null_Pointer;
               end if;
               Memory.Answer.Status := Optimal_Verified;
               Memory.Answer.Total := Int64 (Solution.Total);
               Copy_In (Solution.Flow, Memory.Answer.Flow, Good);
               Copy_In (Solution.Potential, Memory.Answer.Potential, Good);
            when Solve_Status'Pos (Infeasible_Verified) =>
               if Network.Num_Nodes > 0 and then Solution.Cut = Null_Address
               then
                  return Null_Pointer;
               end if;
               Memory.Answer.Status := Infeasible_Verified;
               Copy_In (Solution.Cut, Memory.Answer.Cut, Good);
            when others =>
               return Success;
         end case;
         if not Good then
            return Invalid_Value;
         end if;
         Flow.Verify (Memory.Net, Memory.Answer, Memory.Work, Is_Verified);
         Verified.all := Boolean'Pos (Is_Verified);
         return Success;
      end;
   end Run_Flow_Check;

   function Flow_Verify
     (Network        : Network_Access;
      Workspace      : Pointer;
      Workspace_Size : Size;
      Solution       : Flow_Solution_Access;
      Verified       : Flag_Access) return Result_Code
   is
   begin
      return Run_Flow_Check
        (Network, Workspace, Workspace_Size, Solution, Verified);
   exception
      when others =>
         return Internal_Error;
   end Flow_Verify;

   --------------------
   -- Transportation --
   --------------------

   --  Num_Nodes and Num_Arcs are those of the network for the goods.
   type Transportation_Memory
     (Num_Sources, Num_Destinations, Num_Nodes, Num_Arcs : Dimension) is
   record
      Cost   : Cost_Matrix (1 .. Num_Sources, 1 .. Num_Destinations);
      Supply : Flow_Vector (1 .. Num_Sources);
      Demand : Flow_Vector (1 .. Num_Destinations);
      Net    : Types.Network (Num_Nodes, Num_Arcs);
      Work   : Flow.Flow_Workspace (Num_Nodes, Num_Arcs);
      Answer : Types.Flow_Solution (Num_Nodes, Num_Arcs);
   end record;

   function Is_Transportation
     (Num_Sources, Num_Destinations : Integer_32) return Boolean
   is
     (Is_Index (Num_Sources) and then Is_Index (Num_Destinations)
      and then
        Flow.Is_Size (Integer (Num_Sources), Integer (Num_Destinations)));

   Transportation_Seal : constant Unsigned_64 := 16#5452_4164_614F_7074#;

   function Transportation_Bytes (S, D : Index) return Storage_Count is
      subtype Sized is Transportation_Memory
        (S, D, Flow.Num_Nodes (S, D), Flow.Num_Arcs (S, D));
   begin
      return Sized'Max_Size_In_Storage_Elements;
   end Transportation_Bytes;

   function Transportation_Workspace_Size
     (Num_Sources, Num_Destinations : Integer_32) return Size
   is
   begin
      if not Is_Transportation (Num_Sources, Num_Destinations) then
         return 0;
      end if;
      return With_Alignment
        (Mark_Size
         + Transportation_Bytes
             (Integer (Num_Sources), Integer (Num_Destinations)));
   exception
      when others =>
         return 0;
   end Transportation_Workspace_Size;

   procedure Run_In_Memory
     (What              : Search_Job;
      Max_Augmentations : Natural;
      Memory            : in out Transportation_Memory;
      Problem           : in out C_Transportation;
      Good              : in out Boolean)
   is
      S    : Index renames Memory.Num_Sources;
      D    : Index renames Memory.Num_Destinations;
      Fits : Boolean;
   begin
      Copy_In (Problem.Cost, Memory.Cost, Good);
      Copy_In (Problem.Supply, Memory.Supply, Good);
      Copy_In (Problem.Demand, Memory.Demand, Good);
      if not Good then
         return;
      end if;
      Flow.Set_Transportation
        (Memory.Cost, Memory.Supply, Memory.Demand, Memory.Net, Fits);
      if not Fits then
         Good := False;
         return;
      end if;
      if What = Solve_It then
         Flow.Solve
           (Memory.Net, Memory.Work, Memory.Answer, Max_Augmentations);
      else
         Flow.Continue
           (Memory.Net, Memory.Work, Memory.Answer, Max_Augmentations);
      end if;
      Problem.Status := Solve_Status'Pos (Memory.Answer.Status);
      Problem.Iterations := Integer_32 (Memory.Answer.Iterations);
      Problem.Can_Continue := Boolean'Pos (Flow.Is_Stopped (Memory.Work));
      Problem.Reserved := 0;
      Problem.Total := Integer_64 (Memory.Answer.Total);
      if Problem.Shipped /= Null_Address then
         for I in 1 .. S loop
            declare
               Target : C_Longs (1 .. D)
               with Import, Address => Row_Start (Problem.Shipped, I, D);
            begin
               for J in 1 .. D loop
                  Target (J) := Integer_64
                    (Memory.Answer.Flow (Flow.Route (S, D, I, J)));
               end loop;
            end;
         end loop;
      end if;
      Copy_Out (Memory.Answer.Potential (1 .. S), Problem.Source_Price);
      if Problem.Destination_Price /= Null_Address then
         declare
            Target : C_Longs (1 .. D)
            with Import, Address => Problem.Destination_Price;
         begin
            for J in 1 .. D loop
               Target (J) := Integer_64 (Memory.Answer.Potential (S + J));
            end loop;
         end;
      end if;
   end Run_In_Memory;

   function Run_Transportation
     (What              : Search_Job;
      Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   with No_Inline;

   function Run_Transportation
     (What              : Search_Job;
      Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   is
      Good : Boolean := True;
   begin
      if Problem = null then
         return Null_Pointer;
      elsif not Is_Transportation
                  (Problem.Num_Sources, Problem.Num_Destinations)
      then
         return Invalid_Size;
      elsif Problem.Cost = Null_Address or else Problem.Supply = Null_Address
        or else Problem.Demand = Null_Address or else Workspace = Null_Address
      then
         return Null_Pointer;
      elsif Max_Augmentations < 0 then
         return Invalid_Value;
      elsif Workspace_Size
              < Transportation_Workspace_Size
                  (Problem.Num_Sources, Problem.Num_Destinations)
      then
         return Workspace_Too_Small;
      end if;
      declare
         S       : constant Index := Integer (Problem.Num_Sources);
         D       : constant Index := Integer (Problem.Num_Destinations);
         V       : constant Index := Flow.Num_Nodes (S, D);
         A       : constant Index := Flow.Num_Arcs (S, D);
         Start   : constant Pointer := Aligned (Workspace);
         Mark    : Workspace_Mark with Import, Address => Start;
         Place   : constant Pointer := Start + Mark_Size;
         Bytes   : constant Storage_Count := Transportation_Bytes (S, D);
         Goes_On : constant Boolean :=
           What = Continue_It
           and then Mark = Mark_Of (Transportation_Seal, Place, Bytes, S, D);
      begin
         --  Until this call has ended well
         Mark.Seal := 0;
         if Goes_On then
            declare
               Memory : Transportation_Memory (S, D, V, A)
               with Import, Address => Place;
            begin
               Run_In_Memory
                 (What, Natural (Max_Augmentations), Memory, Problem.all,
                  Good);
            end;
         else
            declare
               Memory : Transportation_Memory (S, D, V, A)
               with Address => Place;
            begin
               Run_In_Memory
                 (What, Natural (Max_Augmentations), Memory, Problem.all,
                  Good);
            end;
         end if;
         if not Good then
            return Invalid_Value;
         end if;
         if Problem.Can_Continue = 1 then
            Mark := Mark_Of (Transportation_Seal, Place, Bytes, S, D);
         end if;
         return Success;
      end;
   end Run_Transportation;

   function Transportation_Solve
     (Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   is
   begin
      return Run_Transportation
        (Solve_It, Problem, Max_Augmentations, Workspace, Workspace_Size);
   exception
      when others =>
         return Internal_Error;
   end Transportation_Solve;

   function Transportation_Continue
     (Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   is
   begin
      return Run_Transportation
        (Continue_It, Problem, Max_Augmentations, Workspace, Workspace_Size);
   exception
      when others =>
         return Internal_Error;
   end Transportation_Continue;

end Optimization_C;
