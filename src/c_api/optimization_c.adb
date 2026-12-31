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

   API_Version : constant := 1;

   ---------------------------------
   -- The program that loads this --
   ---------------------------------

   --  The size of a workspace could wrap around in 32 bits.
   pragma Compile_Time_Error
     (Standard'Address_Size /= 64, "the C API is for 64-bit systems");

   --  A library has to leave its host alone. When it is loaded, GNAT's
   --  runtime would take over the signals SIGILL (4), SIGABRT (6), SIGBUS (7
   --  on Linux, 10 on macOS), SIGFPE (8) and SIGSEGV (11) of the process, and
   --  with the last one the thread's alternate signal stack: .NET, for one,
   --  needs them. Nothing here does. The checks for null are explicit, and
   --  the solvers are proved to raise no exception.
   pragma Interrupt_State (4, System);
   pragma Interrupt_State (6, System);
   pragma Interrupt_State (7, System);
   pragma Interrupt_State (8, System);
   pragma Interrupt_State (10, System);
   pragma Interrupt_State (11, System);

   --  On Windows, it would also expand the wildcards of the command line.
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

   function Slack_Of
     (Tolerances : Tolerances_Access; Good : in out Boolean)
      return Types.Tolerances
   is
   begin
      if Tolerances = null then
         return Default_Tolerances;
      elsif Tolerances.Primal in Tolerance
        and then Tolerances.Dual in Tolerance
        and then Tolerances.Gap in Tolerance
      then
         return (Tolerances.Primal, Tolerances.Dual, Tolerances.Gap);
      else
         Good := False;
         return Default_Tolerances;
      end if;
   end Slack_Of;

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
   type Job is (Solve_It, Certify_It, Verify_It);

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
         when Solve_It   =>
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

   procedure Copy_Out (Answer : Types.Solution; Solution : in out C_Solution)
   is
   begin
      Solution.Status := Solve_Status'Pos (Answer.Status);
      Solution.Iterations := Integer_32 (Answer.Iterations);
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

   function LP_Workspace_Size
     (Num_Vars, Num_Rows : Integer_32) return Size
   is
   begin
      if not Is_Index (Num_Vars) or else not Is_Dimension (Num_Rows) then
         return 0;
      end if;
      declare
         subtype Sized is
           LP_Memory (Integer (Num_Vars), Integer (Num_Rows));
      begin
         return With_Alignment (Sized'Max_Size_In_Storage_Elements);
      end;
   exception
      when others =>
         return 0;
   end LP_Workspace_Size;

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
         Slack  : constant Types.Tolerances := Slack_Of (Tolerances, Good);
         Start  : constant Pointer := Aligned (Workspace);
         Memory : LP_Memory
           (Integer (Problem.Num_Vars), Integer (Problem.Num_Rows))
         with Address => Start;
      begin
         Copy_In (Problem.all, Memory.Model, Good);
         Copy_In (What, Solution.all, Memory.Answer, Good);
         if not Good then
            return Invalid_Value;
         end if;

         case What is
            when Solve_It =>
               LP.Solve
                 (Memory.Model, Memory.Work, Memory.Answer,
                  Natural (Max_Iterations), Slack);
               Copy_Out (Memory.Answer, Solution.all);

            when Certify_It =>
               if Is_Valid (Memory.Model) then
                  Certificates.Certify (Memory.Model, Memory.Answer, Slack);
               else
                  Memory.Answer.Status := Invalid_Model;
               end if;
               Copy_Out (Memory.Answer, Solution.all);

            when Verify_It =>
               if Is_Valid (Memory.Model) then
                  case Solution.Status is
                     when Solve_Status'Pos (Optimal_Verified)    =>
                        Is_Verified := Certificates.Verify_LP_Optimal
                          (Memory.Model, Memory.Answer, Slack);
                     when Solve_Status'Pos (Infeasible_Verified) =>
                        Is_Verified := Certificates.Verify_Infeasible
                          (Memory.Model, Memory.Answer, Slack);
                     when Solve_Status'Pos (Unbounded_Verified)  =>
                        Is_Verified := Certificates.Verify_Unbounded
                          (Memory.Model, Memory.Answer, Slack);
                     when others                                 =>
                        null;
                  end case;
               end if;
               Verified.all := Boolean'Pos (Is_Verified);
         end case;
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

   --  It lies in front of that memory once a solution has left it in a state
   --  that a warm start can use. Memory of the same size, but with anything
   --  else in it, could make the solver write where it should not: the sums
   --  of what is there tell whether it has changed since.
   type QP_Mark is record
      Seal               : Unsigned_64;
      Num_Vars, Num_Rows : Integer_32;
      Sum, Sum_Of_Sums   : Unsigned_64;
   end record
   with Convention => C, Size => 256;

   Mark_Size : constant := 32;
   Sealed    : constant Unsigned_64 := 16#5150_4164_614F_7074#;

   type C_Words is array (Storage_Count range <>) of Unsigned_64
   with Convention => C;

   function Mark_Of
     (Num_Vars : Index; Num_Rows : Dimension; Place : Pointer) return QP_Mark
   is
      Memory           : QP_Memory (Num_Vars, Num_Rows)
      with Import, Address => Place;
      Words            : C_Words (1 .. Memory'Size / 64)
      with Import, Address => Place;
      Sum, Sum_Of_Sums : Unsigned_64 := Sealed;  --  not 0, for zeros
   begin
      for Word of Words loop
         Sum := Sum + Word;
         Sum_Of_Sums := Sum_Of_Sums + Sum;
      end loop;
      return (Sealed, Integer_32 (Num_Vars), Integer_32 (Num_Rows), Sum,
              Sum_Of_Sums);
   end Mark_Of;

   function QP_Workspace_Size
     (Num_Vars, Num_Rows : Integer_32) return Size
   is
   begin
      if not Is_Index (Num_Vars) or else not Is_Dimension (Num_Rows) then
         return 0;
      end if;
      declare
         subtype Sized is
           QP_Memory (Integer (Num_Vars), Integer (Num_Rows));
      begin
         return
           With_Alignment (Sized'Max_Size_In_Storage_Elements + Mark_Size);
      end;
   exception
      when others =>
         return 0;
   end QP_Workspace_Size;

   procedure Run_In_Memory
     (What           : Job;
      Problem        : C_Problem;
      Q              : Pointer;
      Warm           : Boolean;
      Max_Iterations : Natural;
      Slack          : Types.Tolerances;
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
         when Solve_It =>
            if Warm then
               QP.Solve_Again
                 (Memory.Model, Memory.Work, Memory.Answer, Max_Iterations,
                  Slack);
            else
               QP.Solve
                 (Memory.Model, Memory.Work, Memory.Answer, Max_Iterations,
                  Slack);
            end if;
            Copy_Out (Memory.Answer, Solution);

         when Certify_It =>
            if Is_Valid (Memory.Model) then
               Certificates.Certify (Memory.Model, Memory.Answer, Slack);
            else
               Memory.Answer.Status := Invalid_Model;
            end if;
            Copy_Out (Memory.Answer, Solution);

         when Verify_It =>
            if Is_Valid (Memory.Model) then
               case Solution.Status is
                  when Solve_Status'Pos (Optimal_Verified)    =>
                     Is_Verified := Certificates.Verify_QP_Optimal
                       (Memory.Model, Memory.Answer, Slack);
                  when Solve_Status'Pos (Infeasible_Verified) =>
                     Is_Verified := Certificates.Verify_Infeasible
                       (Memory.Model.Linear, Memory.Answer, Slack);
                  when Solve_Status'Pos (Unbounded_Verified)  =>
                     Is_Verified := Certificates.Verify_Unbounded
                       (Memory.Model, Memory.Answer.X, Memory.Answer.Ray,
                        Slack);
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
         Slack : constant Types.Tolerances := Slack_Of (Tolerances, Good);
         N     : constant Index := Integer (Problem.Num_Vars);
         M     : constant Dimension := Integer (Problem.Num_Rows);
         Start : constant Pointer := Aligned (Workspace);
         Mark  : QP_Mark with Import, Address => Start;
         Place : constant Pointer := Start + Mark_Size;
         Warm  : constant Boolean :=
           Warm_Start = 1 and then Mark = Mark_Of (N, M, Place);
      begin
         --  Until this call has ended well
         Mark.Seal := 0;
         if Warm then
            declare
               Memory : QP_Memory (N, M) with Import, Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Q, True, Natural (Max_Iterations), Slack,
                  Memory, Solution.all, Good, Is_Verified);
            end;
         else
            declare
               Memory : QP_Memory (N, M) with Address => Place;
            begin
               Run_In_Memory
                 (What, Problem.all, Q, False, Natural (Max_Iterations),
                  Slack, Memory, Solution.all, Good, Is_Verified);
            end;
         end if;
         if not Good then
            return Invalid_Value;
         end if;
         if What = Solve_It then
            Mark := Mark_Of (N, M, Place);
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

   function MIP_Workspace_Size
     (Num_Vars, Num_Rows, Max_Nodes : Integer_32) return Size
   is
   begin
      if not Is_Index (Num_Vars) or else not Is_Dimension (Num_Rows)
        or else not Is_Index (Max_Nodes)
      then
         return 0;
      end if;
      declare
         subtype Sized is MIP_Memory
           (Integer (Num_Vars), Integer (Num_Rows), Integer (Max_Nodes));
      begin
         return With_Alignment (Sized'Max_Size_In_Storage_Elements);
      end;
   exception
      when others =>
         return 0;
   end MIP_Workspace_Size;

   function Run_MIP
     (Problem        : Problem_Access;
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
         Slack  : constant Types.Tolerances := Slack_Of (Tolerances, Good);
         Start  : constant Pointer := Aligned (Workspace);
         Memory : MIP_Memory
           (Integer (Problem.Num_Vars), Integer (Problem.Num_Rows),
            Integer (Max_Nodes))
         with Address => Start;
      begin
         Copy_In (Problem.all, Memory.Model.Linear, Good);
         Copy_In (Is_Integer, Memory.Model.Is_Integer, Good);
         if not Good then
            return Invalid_Value;
         end if;
         MIP.Solve
           (Memory.Model, Memory.Work, Memory.Answer, Natural (Max_Solves),
            Natural (Max_Iterations), Slack);
         Solution.Status := Solve_Status'Pos (Memory.Answer.Status);
         Solution.Nodes := Integer_32 (Memory.Answer.Nodes);
         Solution.Iterations := Integer_32 (Memory.Answer.Iterations);
         Solution.Reserved := 0;
         Solution.Objective := Memory.Answer.Objective;
         Solution.Dual_Bound := Memory.Answer.Dual_Bound;
         Copy_Out (Memory.Answer.X, Solution.X);
         Copy_Out (Memory.Answer.Ray, Solution.Ray);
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
        (Problem, Is_Integer, Max_Nodes, Max_Solves, Max_Iterations,
         Tolerances, Workspace, Workspace_Size, Solution);
   exception
      when others =>
         return Internal_Error;
   end MIP_Solve;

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

   function Flow_Workspace_Size
     (Num_Nodes, Num_Arcs : Integer_32) return Size
   is
   begin
      if not Is_Dimension (Num_Nodes) or else not Is_Dimension (Num_Arcs) then
         return 0;
      end if;
      declare
         subtype Sized is
           Flow_Memory (Integer (Num_Nodes), Integer (Num_Arcs));
      begin
         return With_Alignment (Sized'Max_Size_In_Storage_Elements);
      end;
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

   function Run_Flow
     (Network           : Network_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size;
      Solution          : Flow_Solution_Access) return Result_Code
   with No_Inline;

   function Run_Flow
     (Network           : Network_Access;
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
         Start  : constant Pointer := Aligned (Workspace);
         Memory : Flow_Memory
           (Integer (Network.Num_Nodes), Integer (Network.Num_Arcs))
         with Address => Start;
      begin
         Copy_In (Network.all, Memory.Net, Good);
         if not Good then
            return Invalid_Value;
         end if;
         Flow.Solve
           (Memory.Net, Memory.Work, Memory.Answer,
            Natural (Max_Augmentations));
         Solution.Status := Solve_Status'Pos (Memory.Answer.Status);
         Solution.Iterations := Integer_32 (Memory.Answer.Iterations);
         Solution.Total := Integer_64 (Memory.Answer.Total);
         Copy_Out (Memory.Answer.Flow, Solution.Flow);
         Copy_Out (Memory.Answer.Potential, Solution.Potential);
         Copy_Out (Memory.Answer.Cut, Solution.Cut);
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
        (Network, Max_Augmentations, Workspace, Workspace_Size, Solution);
   exception
      when others =>
         return Internal_Error;
   end Flow_Solve;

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
         Memory : Flow_Memory
           (Integer (Network.Num_Nodes), Integer (Network.Num_Arcs))
         with Address => Start;
      begin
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

   function Transportation_Workspace_Size
     (Num_Sources, Num_Destinations : Integer_32) return Size
   is
   begin
      if not Is_Transportation (Num_Sources, Num_Destinations) then
         return 0;
      end if;
      declare
         S : constant Index := Integer (Num_Sources);
         D : constant Index := Integer (Num_Destinations);
         subtype Sized is Transportation_Memory
           (S, D, Flow.Num_Nodes (S, D), Flow.Num_Arcs (S, D));
      begin
         return With_Alignment (Sized'Max_Size_In_Storage_Elements);
      end;
   exception
      when others =>
         return 0;
   end Transportation_Workspace_Size;

   function Run_Transportation
     (Problem           : Transportation_Access;
      Max_Augmentations : Integer_32;
      Workspace         : Pointer;
      Workspace_Size    : Size) return Result_Code
   with No_Inline;

   function Run_Transportation
     (Problem           : Transportation_Access;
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
         S      : constant Index := Integer (Problem.Num_Sources);
         D      : constant Index := Integer (Problem.Num_Destinations);
         Start  : constant Pointer := Aligned (Workspace);
         Memory : Transportation_Memory
           (S, D, Flow.Num_Nodes (S, D), Flow.Num_Arcs (S, D))
         with Address => Start;
         Fits   : Boolean;
      begin
         Copy_In (Problem.Cost, Memory.Cost, Good);
         Copy_In (Problem.Supply, Memory.Supply, Good);
         Copy_In (Problem.Demand, Memory.Demand, Good);
         if not Good then
            return Invalid_Value;
         end if;
         Flow.Set_Transportation
           (Memory.Cost, Memory.Supply, Memory.Demand, Memory.Net, Fits);
         if not Fits then
            return Invalid_Value;
         end if;
         Flow.Solve
           (Memory.Net, Memory.Work, Memory.Answer,
            Natural (Max_Augmentations));
         Problem.Status := Solve_Status'Pos (Memory.Answer.Status);
         Problem.Iterations := Integer_32 (Memory.Answer.Iterations);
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
                  Target (J) :=
                    Integer_64 (Memory.Answer.Potential (S + J));
               end loop;
            end;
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
        (Problem, Max_Augmentations, Workspace, Workspace_Size);
   exception
      when others =>
         return Internal_Error;
   end Transportation_Solve;

end Optimization_C;
