pragma Ada_2022;

package body Optimization.QP
  with SPARK_Mode
is
   use Optimization.Tableau;

   --  A free variable adds curvature if more than this part of its own is
   --  left without that of the free variables before it. The rounding errors
   --  in what is left are about 1.0E-14 of its own, so that more than this is
   --  right to three digits: a step to the lowest point then leaves a
   --  thousandth of the way, or less.
   Least_Share : constant := 1.0E-11;

   --  Its own curvature is a sum with elements of the scaled Q, which are
   --  close to one before Cost_Scale. Less than this part of that can be a
   --  rounding error of the sum.
   Least_Curvature : constant := 1.0E-14;

   --  A variable that adds no curvature has the pivot zero. All others are
   --  larger than this, since Cost_Scale is at least 2.0 ** (-70).
   Pivot_Limit : constant := 1.0E-40;

   --  The curvature of the scaled objective is close to one. If more than
   --  this curves down, that is no rounding error.
   Bend_Floor : constant := 1.0E-8;

   function Same_Size
     (Model : Quadratic_Problem; Work : Workspace) return Boolean
   is
     (Work.Num_Vars = Model.Num_Vars and then Work.Num_Rows = Model.Num_Rows)
   with Global => null;

   --  The dictionary and the list of the free columns stay in range.
   function Is_Workspace (Work : Workspace) return Boolean is
     (Is_Dictionary (Work.Core)
      and then Work.Num_Free <= Work.Num_Vars
      and then Work.Num_Factored <= Work.Num_Free
      and then
      (for all K in 1 .. Work.Num_Vars => Work.Free (K) <= Work.Num_Vars))
   with Global => null;

   -----------------------
   -- Loading a problem --
   -----------------------

   --  A variable with curvature of its own gets the scale that brings this
   --  close to one or, if it is negative, which Find_Bend is to notice, to
   --  minus one. The others get that of their columns in A.
   procedure Set_Scales (Model : Quadratic_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model.Linear, D)
   is
      Passes : constant := 2;
      Own    : Coeff_Float;
   begin
      for J in 1 .. D.Num_Vars loop
         Own := abs Model.Q (J, J);
         D.Col_Scale (J) :=
           Balance (Long_Float'Min (Own, 1.0), Long_Float'Max (Own, 1.0));
      end loop;
      for Pass in 1 .. Passes loop
         Scale_Rows (Model.Linear, D);
         for J in 1 .. D.Num_Vars loop
            if Model.Q (J, J) = 0.0 then
               Scale_Column (Model.Linear, D, J);
            end if;
         end loop;
      end loop;
      Scale_Costs (Model.Linear, D);
   end Set_Scales;

   --  Every element of Free is a column of a matrix with this many of them.
   function In_Range (Free : Index_Vector) return Boolean is
     (for all K in Free'Range => Free (K) <= Free'Last)
   with Global => null;

   --  Gaussian elimination of the scaled Q, with the largest pivots first:
   --  Free (1 .. Rank) are the columns of the pivots, L has the factors in
   --  these columns, and the rest of Q in the others.
   procedure Eliminate
     (Q     : Matrix;
      Scale : Scale_Vector;
      L     : in out Number_Matrix;
      Free  : in out Index_Vector;
      Rank  : out Dimension)
   with
     Global => null,
     Pre    => Free'First = 1 and then Free'Last in Index
       and then Q'First (1) = 1 and then Q'Last (1) = Free'Last
       and then Q'First (2) = 1 and then Q'Last (2) = Free'Last
       and then L'First (1) = 1 and then L'Last (1) = Free'Last
       and then L'First (2) = 1 and then L'Last (2) = Free'Last
       and then Scale'First = 1 and then Scale'Last = Free'Last,
     Post   => In_Range (Free)
   is
      N             : constant Index := Free'Last;
      Best, A, B, P : Index;
      Own, Factor   : Number;
   begin
      Rank := 0;
      for I in 1 .. N loop
         for J in 1 .. N loop
            L (I, J) := Q (I, J) * Scale (I) * Scale (J);
         end loop;
         Free (I) := I;
         pragma Loop_Invariant (for all K in 1 .. I => Free (K) <= N);
      end loop;

      for K in 1 .. N loop
         pragma Loop_Invariant (In_Range (Free));
         Best := K;
         for I in K + 1 .. N loop
            if L (Free (I), Free (I)) > L (Free (Best), Free (Best)) then
               Best := I;
            end if;
            pragma Loop_Invariant (Best in K .. N);
         end loop;
         P := Free (Best);
         Free (Best) := Free (K);
         Free (K) := P;
         Own := L (P, P);
         exit when Own <= Bend_Floor * 0.01;
         Rank := K;
         for I in K + 1 .. N loop
            A := Free (I);
            Factor := Clamp (L (A, P) / Own);
            if Factor /= 0.0 then
               for J in K + 1 .. N loop
                  B := Free (J);
                  L (A, B) := Plus_Product (L (A, B), -Factor, L (P, B));
               end loop;
            end if;
            L (A, P) := Factor;
         end loop;
      end loop;
   end Eliminate;

   --  Looks for a direction along which the objective clearly curves down:
   --  that elimination leaves nothing of a positive semidefinite matrix. Uses
   --  L, Free and Part.
   procedure Find_Bend
     (Q     : Matrix;
      Scale : Scale_Vector;
      L     : in out Number_Matrix;
      Free  : in out Index_Vector;
      Part  : in out Number_Vector;
      Ray   : in out Vector;
      Found : out Boolean)
   with
     Global => null,
     Pre    => Free'First = 1 and then Free'Last in Index
       and then Q'First (1) = 1 and then Q'Last (1) = Free'Last
       and then Q'First (2) = 1 and then Q'Last (2) = Free'Last
       and then L'First (1) = 1 and then L'Last (1) = Free'Last
       and then L'First (2) = 1 and then L'Last (2) = Free'Last
       and then Scale'First = 1 and then Scale'Last = Free'Last
       and then Part'First = 1 and then Part'Last = Free'Last
       and then Ray'First = 1 and then Ray'Last = Free'Last,
     Post   => In_Range (Free)
   is
      N        : constant Index := Free'Last;
      Rank     : Dimension;
      A, B, P  : Index;
      Factor   : Number;
      One, Two : Dimension := 0;
   begin
      Eliminate (Q, Scale, L, Free, Rank);

      --  What is left has to be zero.
      Search : for I in Rank + 1 .. N loop
         A := Free (I);
         if L (A, A) < -Bend_Floor then
            One := A;
            exit Search;
         end if;
         for J in Rank + 1 .. I - 1 loop
            B := Free (J);
            if abs L (A, B) > Bend_Floor then
               One := A;
               Two := B;
               exit Search;
            end if;
         end loop;
      end loop Search;

      Found := One /= 0;
      if not Found then
         return;
      end if;
      Part := [others => 0.0];
      Part (One) := 1.0;
      if Two /= 0 then
         Part (Two) := (if L (One, Two) > 0.0 then -1.0 else 1.0);
      end if;
      for K in reverse 1 .. Rank loop
         P := Free (K);
         Factor := 0.0;
         for I in K + 1 .. N loop
            A := Free (I);
            Factor := Plus_Product (Factor, -L (A, P), Part (A));
         end loop;
         Part (P) := Factor;
      end loop;
      for V in 1 .. N loop
         Ray (V) := Part (V) * Scale (V);
      end loop;
   end Find_Bend;

   --  An element of the scaled Q
   function Scaled
     (Model : Quadratic_Problem; D : Dictionary; I, J : Index) return Number
   is
     (Model.Q (I, J) * D.Col_Scale (I) * D.Col_Scale (J) * D.Cost_Scale)
   with
     Global => null,
     Pre    => Same_Size (Model.Linear, D)
       and then I <= D.Num_Vars and then J <= D.Num_Vars;

   --  Adds Factor times row From of Source to row To of Target. In a call,
   --  this loop would be slower.
   procedure Add_Row
     (Target : in out Number_Matrix;
      To     : Index;
      Factor : Number;
      Source : Number_Matrix;
      From   : Index)
   with
     Inline_Always,
     Global => null,
     Pre    => To in Target'Range (1) and then From in Source'Range (1)
       and then Target'First (2) = Source'First (2)
       and then Target'Last (2) = Source'Last (2)
   is
   begin
      for J in Target'Range (2) loop
         Target (To, J) :=
           Plus_Product (Target (To, J), Factor, Source (From, J));
      end loop;
   end Add_Row;

   --  X = Z * (the variables outside the basis) gives the objective H = Z' *
   --  Q * Z in these. This is QZ = Q * Z for the scaled Q.
   procedure Set_Products
     (Model : Quadratic_Problem;
      D     : Dictionary;
      QZ    : out Number_Matrix)
   with
     Global => null,
     Pre    => Same_Size (Model.Linear, D) and then Is_Dictionary (D)
       and then QZ'First (1) = 1 and then QZ'Last (1) = D.Num_Vars
       and then QZ'First (2) = 1 and then QZ'Last (2) = D.Num_Vars
   is
      V      : Variable;
      Factor : Number;
   begin
      QZ := [others => [others => 0.0]];
      for I in 1 .. D.Num_Vars loop
         for J in 1 .. D.Num_Vars loop
            V := D.N_Var (J);
            if not Is_Row (D, V) then
               QZ (I, J) := Scaled (Model, D, I, V);
            end if;
         end loop;
         for K in 1 .. D.Num_Rows loop
            V := D.B_Var (K);
            if not Is_Row (D, V) then
               Factor := Scaled (Model, D, I, V);
               if Factor /= 0.0 then
                  Add_Row (QZ, I, Factor, D.T, K);
               end if;
            end if;
         end loop;
      end loop;
   end Set_Products;

   --  H = Z' * QZ
   procedure Multiply_Products
     (D : Dictionary; QZ : Number_Matrix; H : out Number_Matrix)
   with
     Global => null,
     Pre    => Is_Dictionary (D)
       and then QZ'First (1) = 1 and then QZ'Last (1) = D.Num_Vars
       and then QZ'First (2) = 1 and then QZ'Last (2) = D.Num_Vars
       and then H'First (1) = 1 and then H'Last (1) = D.Num_Vars
       and then H'First (2) = 1 and then H'Last (2) = D.Num_Vars
   is
      V      : Variable;
      Factor : Number;
   begin
      H := [others => [others => 0.0]];
      for I in 1 .. D.Num_Vars loop
         V := D.N_Var (I);
         if not Is_Row (D, V) then
            for J in 1 .. D.Num_Vars loop
               H (I, J) := QZ (V, J);
            end loop;
         end if;
      end loop;
      for K in 1 .. D.Num_Rows loop
         V := D.B_Var (K);
         if not Is_Row (D, V) then
            for I in 1 .. D.Num_Vars loop
               Factor := D.T (K, I);
               if Factor /= 0.0 then
                  Add_Row (H, I, Factor, QZ, V);
               end if;
            end loop;
         end if;
      end loop;
   end Multiply_Products;

   --  H for the basis at hand; uses L.
   procedure Set_Hessian (Model : Quadratic_Problem; Work : in out Workspace)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then Work.Num_Factored = 0
   is
   begin
      Work.Num_Factored := 0;
      Set_Products (Model, Work.Core, QZ => Work.L);
      Multiply_Products (Work.Core, QZ => Work.L, H => Work.H);
   end Set_Hessian;

   --  Lists the free columns; a variable without bounds becomes one of them.
   procedure Set_Free (Work : in out Workspace)
   with
     Global => null,
     Pre    => Is_Workspace (Work) and then Work.Num_Factored = 0,
     Post   => Is_Workspace (Work)
   is
   begin
      Work.Num_Free := 0;
      for J in 1 .. Work.Num_Vars loop
         pragma Loop_Invariant (Is_Workspace (Work));
         pragma Loop_Invariant (Work.Num_Free < J);
         if Place_Of (Work.Core, Work.Core.N_Var (J)) in At_Zero | Between
         then
            Put (Work.Core, Work.Core.N_Var (J), Between);
            Work.Num_Free := Work.Num_Free + 1;
            Work.Free (Work.Num_Free) := J;
         end if;
      end loop;
   end Set_Free;

   ----------------------
   -- The free columns --
   ----------------------

   procedure Join (Work : in out Workspace; Q : Index)
   with
     Global => null,
     Pre    => Is_Workspace (Work) and then Q <= Work.Num_Vars,
     Post   => Is_Workspace (Work)
   is
   begin
      if Work.Num_Free < Work.Num_Vars then
         Put (Work.Core, Work.Core.N_Var (Q), Between);
         Work.Num_Free := Work.Num_Free + 1;
         Work.Free (Work.Num_Free) := Q;
      end if;
   end Join;

   --  L and Pivot of N free variables without the one in place K. What it was
   --  of H, Pivot (K) times two elements of column K of L, goes to those after
   --  it, one by one. N becomes the number of variables for which L and Pivot
   --  are right: only those before the next one without curvature. Uses Part
   --  and the elements of row K of L above the diagonal.
   procedure Take_Out
     (L     : in out Number_Matrix;
      Pivot : in out Number_Vector;
      K     : Index;
      N     : in out Dimension;
      Part  : in out Number_Vector)
   with
     Global => null,
     Pre    => L'First (1) = 1 and then L'First (2) = 1
       and then Pivot'First = 1 and then Part'First = 1
       and then K <= N
       and then N <= L'Last (1) and then N <= L'Last (2)
       and then N <= Pivot'Last and then N <= Part'Last,
     Post   => N < N'Old
   is
      Share          : Number := Pivot (K);
      Sum, Rest, Own : Number;
   begin
      for I in K + 1 .. N loop
         pragma Loop_Invariant (N = N'Loop_Entry);
         if Pivot (I) < Pivot_Limit then
            N := I - 2;
            return;
         end if;
         for J in 1 .. K - 1 loop
            L (I - 1, J) := L (I, J);
         end loop;
         Sum := L (I, K);
         for J in K + 1 .. I - 1 loop
            Sum := Plus_Product (Sum, -Part (J), L (I, J));
            L (I - 1, J - 1) := Plus_Product (L (I, J), L (K, J), Sum);
         end loop;
         Rest := Clamp (Share * Sum);
         Own := Long_Float'Max
           (Pivot (I), Plus_Product (Pivot (I), Rest, Sum));
         Share := Clamp (Share * Clamp (Pivot (I) / Own));
         Pivot (I - 1) := Own;
         Part (I) := Sum;
         L (K, I) := Clamp (Rest / Own);
      end loop;
      N := N - 1;
   end Take_Out;

   procedure Drop (Work : in out Workspace; Q : Index)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
   begin
      for K in 1 .. Work.Num_Free loop
         if Work.Free (K) = Q then
            for I in K .. Work.Num_Free - 1 loop
               Work.Free (I) := Work.Free (I + 1);
               pragma Loop_Invariant
                 (for all J in 1 .. Work.Num_Vars =>
                    Work.Free (J) <= Work.Num_Vars);
            end loop;
            Work.Num_Free := Work.Num_Free - 1;
            if K <= Work.Num_Factored then
               Take_Out (Work.L, Work.Pivot, K, Work.Num_Factored, Work.Part);
            end if;
            return;
         end if;
      end loop;
   end Drop;

   --  The same H in other variables: the old one of column Q is the sum of
   --  T (R, J) times the new one of column J, over all J. Part is just room.
   procedure Exchange
     (H    : in out Number_Matrix;
      T    : Number_Matrix;
      R, Q : Index;
      Part : out Number_Vector)
   with
     Global => null,
     Pre    => H'First (1) = 1 and then H'Last (1) = Part'Last
       and then H'First (2) = 1 and then H'Last (2) = Part'Last
       and then T'First (2) = 1 and then T'Last (2) = Part'Last
       and then Part'First = 1
       and then R in T'Range (1) and then Q <= Part'Last
   is
      Own  : constant Number := H (Q, Q);
      Unit : constant Number := T (R, Q);
      A, P : Number;
   begin
      for J in Part'Range loop
         Part (J) := Plus_Product (H (Q, J), Clamp (0.5 * Own), T (R, J));
      end loop;
      for I in Part'Range loop
         A := T (R, I);
         P := Part (I);
         if I /= Q and then (A /= 0.0 or else P /= 0.0) then
            for J in Part'Range loop
               H (I, J) := Clamp
                 (H (I, J) + (A * Part (J) + P * T (R, J)));
            end loop;
         end if;
      end loop;
      for J in Part'Range loop
         H (Q, J) := Clamp (Plus_Product (H (Q, J), Own, T (R, J)) * Unit);
         H (J, Q) := H (Q, J);
      end loop;
      H (Q, Q) := Clamp (Clamp (Own * Unit) * Unit);
   end Exchange;

   --  H after Tableau.Swap has exchanged the variables of row R and column Q.
   --  Uses Part.
   procedure Exchange_Hessian (Work : in out Workspace; R, Q : Index)
   with
     Global => null,
     Pre    => Is_Workspace (Work)
       and then R <= Work.Num_Rows and then Q <= Work.Num_Vars,
     Post   => Is_Workspace (Work)
   is
   begin
      Exchange (Work.H, Work.Core.T, R, Q, Work.Part);
      Work.Num_Factored := 0;
   end Exchange_Hessian;

   --  Completes L and Pivot for all free columns.
   procedure Factor_Free (Work : in out Workspace)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
       and then Work.Num_Factored = Work.Num_Free
   is
      A              : Index;
      Own, Rest, Sum : Number;
   begin
      for I in Work.Num_Factored + 1 .. Work.Num_Free loop
         A := Work.Free (I);
         Own := Work.H (A, A);
         Rest := Own;
         for K in 1 .. I - 1 loop
            Sum := 0.0;
            if Work.Pivot (K) >= Pivot_Limit then
               Sum := Work.H (A, Work.Free (K));
               for J in 1 .. K - 1 loop
                  Sum := Plus_Product (Sum, -Work.L (I, J), Work.L (K, J));
               end loop;
            end if;
            Work.L (I, K) := Sum;
         end loop;
         for K in 1 .. I - 1 loop
            if Work.Pivot (K) >= Pivot_Limit then
               Sum := Work.L (I, K);
               Work.L (I, K) := Clamp (Sum / Work.Pivot (K));
               Rest := Plus_Product (Rest, -Sum, Work.L (I, K));
            end if;
         end loop;
         Work.Pivot (I) :=
           (if Rest >= Least_Curvature * Work.Core.Cost_Scale
              and then Rest > Least_Share * Own
            then Rest else 0.0);
      end loop;
      Work.Num_Factored := Work.Num_Free;
   end Factor_Free;

   -----------
   -- Steps --
   -----------

   --  How large a number of X can be, in the units of the scaled problem, and
   --  still be nothing but a rounding error. With a curvature close to one,
   --  the numbers are as large as the costs there if nothing else makes them
   --  larger. If the best point is the origin, rounding errors are all that
   --  there is of X: they become smaller with each step, and are zero once
   --  they are below Least_X. Values that were right before they moved by
   --  Moved have only the rounding errors of this way: far smaller numbers can
   --  be right, too.
   function Dust_Size
     (Model : Quadratic_Problem; Work : Workspace; Moved : Number)
      return Number
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work)
   is
      Least_X : constant := 1.0E-25;
      Largest : Number := 0.0;
   begin
      for V in 1 .. Work.Num_Vars loop
         Largest := Long_Float'Max
           (Largest,
            Long_Float'Max
              (Clamp (abs Work.X (V) / Work.Core.Col_Scale (V)),
               abs Model.Linear.Cost (V) * Work.Core.Col_Scale (V)));
      end loop;
      return
        Clamp (if Moved < Largest then Work.Dust * Moved
               else Long_Float'Max (Least_X, Work.Dust * Largest));
   end Dust_Size;

   --  Rounding errors in X become zero. Otherwise they could be all that a
   --  slope consists of, and its sign would mean nothing.
   procedure Drop_Dust
     (Model : Quadratic_Problem; Work : in out Workspace; Moved : Number)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Least : constant Number := Dust_Size (Model, Work, Moved);
   begin
      for V in 1 .. Work.Num_Vars loop
         if Clamp (abs Work.X (V) / Work.Core.Col_Scale (V)) <= Least then
            Work.X (V) := 0.0;
         end if;
      end loop;
   end Drop_Dust;

   --  Slope: how fast the objective rises at X along the variable I. Sizes
   --  and Sums: what the rounding error of this sum depends on, as in
   --  Dictionary.
   procedure Get_Slope
     (Model              : Quadratic_Problem;
      X                  : Vector;
      I                  : Index;
      Slope, Sizes, Sums : out Finite_Float)
   with
     Global => null,
     Pre    => I <= Model.Num_Vars
       and then X'First = 1 and then X'Last = Model.Num_Vars
   is
      Term : Finite_Float;
   begin
      Slope := Model.Linear.Cost (I);
      Sizes := abs Slope;
      Sums := 0.0;
      for J in 1 .. Model.Num_Vars loop
         Term := Plus_Wide (0.0, Model.Q (I, J), X (J));
         if Term /= 0.0 then
            Slope := Plus_Wide (Slope, Term, 1.0);
            Sizes := Plus_Wide (Sizes, abs Term, 1.0);
            Sums := Plus_Wide (Sums, abs Term, 1.0);
            Sums := Plus_Wide (Sums, abs Slope, 1.0);
         end if;
      end loop;
   end Get_Slope;

   --  The slopes of the objective at X become the costs. Size is the largest
   --  Cost_Size.
   procedure Set_Costs
     (Model : Quadratic_Problem;
      X     : Vector;
      D     : in out Dictionary;
      Size  : out Number)
   with
     Global => null,
     Pre    => Same_Size (Model.Linear, D) and then Is_Dictionary (D)
       and then X'First = 1 and then X'Last = Model.Num_Vars,
     Post   => Is_Dictionary (D) and then Size >= 0.0
   is
      Slope, Sizes, Sums : Finite_Float;
      Factor             : Number;
   begin
      Size := 0.0;
      for I in 1 .. D.Num_Vars loop
         Get_Slope (Model, X, I, Slope, Sizes, Sums);
         Factor := D.Col_Scale (I) * D.Cost_Scale;
         D.Cost (I) := Clamp (Slope * Factor);
         D.Cost_Size (I) := Clamp (Sizes * Factor);
         D.Cost_Sums (I) := Clamp (Sums * Factor);
         Size := Long_Float'Max (Size, D.Cost_Size (I));
         pragma Loop_Invariant (Size >= 0.0);
      end loop;
   end Set_Costs;

   --  The point that the values make, and the slopes of the objective there.
   --  What is small next to Moved counts as a rounding error (Drop_Dust): it
   --  is the length of the last step, or Limit for values that have just been
   --  computed anew, or zero if all of them are to stay as they are. Noise is
   --  how large the rounding errors of the slopes can be.
   procedure Set_Slopes
     (Model : Quadratic_Problem;
      Work  : in out Workspace;
      Moved : Number;
      Noise : out Small_Number)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Part_Of_All : constant := 1.0E-13;
      Size        : Number;
   begin
      Get_Point (Model.Linear, Work.Core, Work.X);
      Drop_Dust (Model, Work, Moved);
      Set_Costs (Model, Work.X, Work.Core, Size);
      Set_Basic_Costs (Work.Core);
      Set_Prices (Work.Core);
      Noise := Long_Float'Min (1.0, Size * Part_Of_All);
   end Set_Slopes;

   --  No free variable can lower the objective by itself.
   function Is_Settled
     (Work : Workspace; Tolerance : Small_Number) return Boolean
   is
     (for all K in 1 .. Work.Num_Free =>
        abs Work.Core.Price (Work.Free (K)) <= Tolerance)
   with
     Global => null,
     Pre    => Is_Workspace (Work);

   --  The slopes of the free variables from the prices that Set_True_Prices
   --  leaves, without the rounding errors among these: each is judged by the
   --  sizes of its own terms. The noise of the largest costs can hide how far
   --  a variable with small costs is from its best value.
   procedure Set_Own_Slopes (Work : in out Workspace)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
       and then Work.Num_Free = Work.Num_Free'Old
       and then Work.Num_Factored = Work.Num_Factored'Old
   is
      --  The known bound for the rounding error of a sum with a term for each
      --  row and each variable, relative to the sizes of its terms
      Sum_Noise : constant Small_Number := 2.0
        * Long_Float'Model_Epsilon
        * Long_Float (Work.Num_Vars + Work.Num_Rows + 2);

      --  The price of the variable V unless it is a rounding error
      function Own_Price (V : Variable) return Number is
        (if Is_Row (Work.Core, V)
           or else abs Work.Core.Col_Price (V)
                     <= Sum_Noise * Work.Core.Col_Size (V)
         then 0.0
         else Work.Core.Col_Price (V))
      with Pre => V <= Work.Num_Vars + Work.Num_Rows;

      J     : Index;
      Price : Number;
   begin
      for K in 1 .. Work.Num_Free loop
         J := Work.Free (K);
         Work.Core.Price (J) := Own_Price (Work.Core.N_Var (J));
      end loop;
      for I in 1 .. Work.Num_Rows loop
         Price := Own_Price (Work.Core.B_Var (I));
         if Price /= 0.0 then
            for K in 1 .. Work.Num_Free loop
               J := Work.Free (K);
               Work.Core.Price (J) := Plus_Product
                 (Work.Core.Price (J), Price, Work.Core.T (I, J));
            end loop;
         end if;
      end loop;
   end Set_Own_Slopes;

   --  Solves L * C * L' * X = Part, where C has the diagonal Pivot, for the
   --  first N variables, and puts X into Part. Is_Flat: a variable without
   --  curvature is left with a slope, and X is a way down that has none.
   procedure Solve_Factored
     (L         : Number_Matrix;
      Pivot     : Number_Vector;
      N         : Dimension;
      Tolerance : Small_Number;
      Part      : in out Number_Vector;
      Is_Flat   : out Boolean)
   with
     Global => null,
     Pre    => L'First (1) = 1 and then L'First (2) = 1
       and then Pivot'First = 1 and then Part'First = 1
       and then N <= L'Last (1) and then N <= L'Last (2)
       and then N <= Pivot'Last and then N <= Part'Last
   is
      Flat : Dimension := 0;
      Size : Number := Tolerance;
      Sum  : Number;
   begin
      --  Part = Part / L'. For a variable without curvature this leaves the
      --  slope along the way on which the others make up for it.
      for I in 1 .. N loop
         Sum := Part (I);
         for K in 1 .. I - 1 loop
            Sum := Plus_Product (Sum, -L (I, K), Part (K));
         end loop;
         Part (I) := Sum;
         if Pivot (I) = 0.0 and then abs Sum > Size then
            Flat := I;
            Size := abs Sum;
         end if;
      end loop;

      Is_Flat := Flat /= 0;
      for I in 1 .. N loop
         if Is_Flat then
            Part (I) :=
              (if I /= Flat then 0.0
               elsif Part (I) > 0.0 then 1.0
               else -1.0);
         elsif Pivot (I) >= Pivot_Limit then
            Part (I) := Clamp (Part (I) / Pivot (I));
         else
            Part (I) := 0.0;
         end if;
      end loop;

      --  Part = Part / L
      for I in reverse 1 .. N loop
         Sum := Part (I);
         if Sum /= 0.0 then
            for K in 1 .. I - 1 loop
               Part (K) := Plus_Product (Part (K), -L (I, K), Sum);
            end loop;
         end if;
      end loop;
   end Solve_Factored;

   --  Way: that of the free variables, by Part each, in units of the largest
   --  one, which is Size. Ways of up to Least of these units are zero, and all
   --  of them are if Size is.
   procedure Set_Way
     (Free     : Index_Vector;
      Num_Free : Dimension;
      Part     : Number_Vector;
      Least    : Small_Number;
      Way      : out Number_Vector;
      Size     : out Number)
   with
     Global => null,
     Pre    => Free'First = 1 and then Num_Free <= Free'Last
       and then Part'First = 1 and then Num_Free <= Part'Last
       and then Way'First = 1
       and then (for all K in 1 .. Num_Free => Free (K) <= Way'Last)
   is
      Sum : Number;
   begin
      Way := [others => 0.0];
      Size := 0.0;
      for K in 1 .. Num_Free loop
         Size := Long_Float'Max (Size, abs Part (K));
      end loop;
      if Size < 1.0E-100 then
         Size := 0.0;
         return;
      end if;
      for K in 1 .. Num_Free loop
         Sum := Clamp (Part (K) / Size);
         if abs Sum > Least then
            Way (Free (K)) := Sum;
         end if;
      end loop;
   end Set_Way;

   --  The way of the free variables to the point where the objective is
   --  lowest if no bound stops them, which is at the step Reach. Is_Flat: the
   --  objective falls along the way, but has no curvature there, or almost
   --  none, and Reach is for Set_Reach to find. On such a way, a rounding
   --  error could be what curves the objective up in the end. Uses Part.
   procedure Set_Direction
     (Work      : in out Workspace;
      Tolerance : Small_Number;
      Is_Flat   : out Boolean;
      Reach     : out Number)
   with
     Global => null,
     Pre    => Is_Workspace (Work)
       and then Work.Num_Factored = Work.Num_Free,
     Post   => Is_Workspace (Work)
   is
   begin
      for I in 1 .. Work.Num_Free loop
         Work.Part (I) := -Work.Core.Price (Work.Free (I));
      end loop;
      Solve_Factored
        (Work.L, Work.Pivot, Work.Num_Free, Tolerance, Work.Part, Is_Flat);
      Set_Way
        (Work.Free, Work.Num_Free, Work.Part,
         Least => (if Is_Flat then Work.Dust else 0.0),
         Way   => Work.Core.N_Way,
         Size  => Reach);
   end Set_Direction;

   --  How fast the objective falls along the way of the free variables
   function Fall_Of (Work : Workspace) return Number
   with
     Global => null,
     Pre    => Is_Workspace (Work)
   is
      Fall : Number := 0.0;
   begin
      for J in 1 .. Work.Num_Vars loop
         Fall := Plus_Product
           (Fall, -Work.Core.Price (J), Work.Core.N_Way (J));
      end loop;
      return Fall;
   end Fall_Of;

   --  The sizes of the ways of all variables X together
   function Way_Sizes (Work : Workspace) return Number
   with
     Global => null,
     Pre    => Is_Workspace (Work)
   is
      Sizes : Number := 0.0;
   begin
      for J in 1 .. Work.Num_Vars loop
         if not Is_Row (Work.Core, Work.Core.N_Var (J)) then
            Sizes := Clamp (Sizes + abs Work.Core.N_Way (J));
         end if;
      end loop;
      for I in 1 .. Work.Num_Rows loop
         if not Is_Row (Work.Core, Work.Core.B_Var (I)) then
            Sizes := Clamp (Sizes + abs Work.Core.B_Way (I));
         end if;
      end loop;
      return Sizes;
   end Way_Sizes;

   --  The curvature along the way, which is Fall_Of (Work) / Reach, could be a
   --  rounding error of H. It is a sum with elements of the scaled Q, which
   --  are close to one before Cost_Scale, times the ways of two of the
   --  variables X each.
   function Is_Nearly_Flat (Work : Workspace; Reach : Number) return Boolean
   is
     (Fall_Of (Work) < Clamp
        (Reach
         * Clamp (Least_Curvature * Work.Core.Cost_Scale
                  * Way_Sizes (Work) * Way_Sizes (Work))))
   with
     Global => null,
     Pre    => Is_Workspace (Work);

   --  Reach for a way that Is_Flat: what little curvature there may be comes
   --  from Q itself here, with far smaller errors than that of a pivot. It is
   --  none if the proof of a way without an end allows it (Col_Noise). A way
   --  that should have none can still get as much as the square of a rounding
   --  error, which Least_Curve is well above. Uses X.
   procedure Set_Reach
     (Model : Quadratic_Problem;
      Work  : in out Workspace;
      Reach : out Number)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Least_Curve             : constant := 1.0E-20;
      Curve, Curves           : Finite_Float := 0.0;
      Term, Sum, Sizes, Along : Finite_Float;
      V                       : Variable;
   begin
      for J in 1 .. Work.Num_Vars loop
         V := Work.Core.N_Var (J);
         if not Is_Row (Work.Core, V) then
            Work.X (V) := Work.Core.N_Way (J) * Work.Core.Col_Scale (V);
         end if;
      end loop;
      for I in 1 .. Work.Num_Rows loop
         V := Work.Core.B_Var (I);
         if not Is_Row (Work.Core, V) then
            Work.X (V) := Work.Core.B_Way (I) * Work.Core.Col_Scale (V);
         end if;
      end loop;

      for I in 1 .. Work.Num_Vars loop
         Along := Work.X (I);
         if Along /= 0.0 then
            Sum := 0.0;
            Sizes := 0.0;
            for J in 1 .. Work.Num_Vars loop
               Term := Plus_Wide (0.0, Model.Q (I, J), Work.X (J));
               Sum := Plus_Wide (Sum, Term, 1.0);
               Sizes := Plus_Wide (Sizes, abs Term, 1.0);
            end loop;
            Curve := Plus_Wide (Curve, Along, Sum);
            Curves := Plus_Wide (Curves, abs Along, Sizes);
         end if;
      end loop;

      Curve := Plus_Wide (0.0, Curve, Work.Core.Cost_Scale);
      Curves := Plus_Wide (0.0, Curves, Work.Core.Cost_Scale);
      Reach :=
        (if Curve > Least_Curve
           and then Curve > Curves * Work.Core.Col_Noise
         then Clamp (Long_Float'Max (0.0, Fall_Of (Work)) / Curve)
         else Limit);
   end Set_Reach;

   --  Moves the free variables by Step along their way, and the others with
   --  them.
   procedure Take_Step (Work : in out Workspace; Step : Number)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Sum : Number;
   begin
      Advance (Work.Core, Step);
      for I in 1 .. Work.Num_Vars loop
         Sum := 0.0;
         for K in 1 .. Work.Num_Free loop
            Sum := Plus_Product
              (Sum, Work.H (I, Work.Free (K)),
               Work.Core.N_Way (Work.Free (K)));
         end loop;
         Work.Core.Price (I) :=
           Plus_Product (Work.Core.Price (I), Sum, Step);
      end loop;
   end Take_Step;

   --  The free column with the largest element in row R; 0 if they are all
   --  too small to be a pivot
   procedure Choose_Partner
     (Work : Workspace; R : Index; Q : out Dimension)
   with
     Global => null,
     Pre    => Is_Workspace (Work) and then R <= Work.Num_Rows,
     Post   => Q <= Work.Num_Vars
       and then (if Q /= 0 then abs Work.Core.T (R, Q) >= Pivot_Floor)
   is
      Size : Number := Pivot_Floor;
   begin
      Q := 0;
      for K in 1 .. Work.Num_Free loop
         if abs Work.Core.T (R, Work.Free (K)) >= Size then
            Q := Work.Free (K);
            Size := abs Work.Core.T (R, Q);
         end if;
         pragma Loop_Invariant (Q <= Work.Num_Vars);
         pragma Loop_Invariant (Size >= Pivot_Floor);
         pragma Loop_Invariant
           (if Q /= 0 then abs Work.Core.T (R, Q) >= Pivot_Floor);
      end loop;
   end Choose_Partner;

   --  What has a single value, such as an equation, is never free, and has no
   --  place in the basis once a free variable can take it. There it would stop
   --  every step that moves it, and so make each change of the basis a step of
   --  length zero.
   procedure Fix_Rows (Work : in out Workspace)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Q : Dimension;
   begin
      for R in 1 .. Work.Num_Rows loop
         pragma Loop_Invariant (Is_Workspace (Work));
         if Work.Core.B_Low (R) = Work.Core.B_High (R) then
            Choose_Partner (Work, R, Q);
            if Q /= 0 then
               Swap (Work.Core, R, Q, Work.Core.B_Low (R));
               Exchange_Hessian (Work, R, Q);
               Drop (Work, Q);
            end if;
         end if;
      end loop;
   end Fix_Rows;

   --  The largest element that row R has in a free column other than Q
   function Largest_Beside (Work : Workspace; R, Q : Index) return Number
   with
     Global => null,
     Pre    => Is_Workspace (Work)
       and then R <= Work.Num_Rows and then Q <= Work.Num_Vars
   is
      Largest : Number := 0.0;
   begin
      for K in 1 .. Work.Num_Free loop
         if Work.Free (K) /= Q then
            Largest := Long_Float'Max
              (Largest, abs Work.Core.T (R, Work.Free (K)));
         end if;
      end loop;
      return Largest;
   end Largest_Beside;

   --  Where a small step of a free variable moves another one far, and so
   --  every rounding error does, the two change places. The element that they
   --  meet in is the largest of its column, so the exchange changes those of
   --  another free column by no more than the largest one of its row. Change
   --  is the most of all exchanges. An element keeps the rounding error of
   --  what it was, also if it is small afterwards.
   procedure Improve_Basis (Work : in out Workspace; Change : out Number)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Largest : constant := 10.0;
      Q       : Index;
      R       : Dimension;
      Size    : Number;
   begin
      Change := 0.0;
      for K in 1 .. Work.Num_Free loop
         pragma Loop_Invariant (Is_Workspace (Work));
         Q := Work.Free (K);
         R := 0;
         Size := Largest;
         for I in 1 .. Work.Num_Rows loop
            if abs Work.Core.T (I, Q) > Size then
               R := I;
               Size := abs Work.Core.T (I, Q);
            end if;
            pragma Loop_Invariant (R <= I);
            pragma Loop_Invariant (Size >= Largest);
            pragma Loop_Invariant
              (if R /= 0 then abs Work.Core.T (R, Q) >= Largest);
         end loop;
         if R /= 0 then
            Change := Long_Float'Max (Change, Largest_Beside (Work, R, Q));
            Swap (Work.Core, R, Q, Work.Core.B_Value (R));
            Put (Work.Core, Work.Core.N_Var (Q), Between);
            Exchange_Hessian (Work, R, Q);
         end if;
      end loop;
   end Improve_Basis;

   ---------------------------
   -- The active-set method --
   ---------------------------

   --  The objective for the basis at hand
   procedure Load
     (Model : Quadratic_Problem;
      Work  : in out Workspace;
      Noise : out Small_Number)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
   begin
      Set_Slopes (Model, Work, Limit, Noise);
      Set_Hessian (Model, Work);
      Set_Free (Work);
   end Load;

   --  The same for the basis at hand, from the problem itself
   procedure Renew
     (Model : Quadratic_Problem;
      Work  : in out Workspace;
      P     : in out Progress)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
   is
   begin
      Keep_Values (Work.Core);
      Refactor (Model.Linear, Work.Core);
      Set_Bounds (Model.Linear, Work.Core);
      Set_Values (Work.Core);
      Load (Model, Work, P.Noise);
   end Renew;

   --  Makes the basis fit for a step. What changes T changes H by its square.
   --  If this can have cost H more than about six digits, both are computed
   --  anew.
   procedure Prepare_Basis
     (Model : Quadratic_Problem;
      Work  : in out Workspace;
      P     : in out Progress)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
   is
      Most   : constant := 1.0E3;
      Change : Number;
   begin
      Fix_Rows (Work);
      Improve_Basis (Work, Change);
      if Change > Most then
         Renew (Model, Work, P);
      end if;
   end Prepare_Basis;

   --  Computes the slopes anew, and takes back what rounding errors have left
   --  of those of the free variables. The values stay as the steps have made
   --  them: new ones from the dictionary would have the rounding errors of the
   --  largest of them again, which are more than all of a small one.
   procedure Polish
     (Model     : Quadratic_Problem;
      Work      : in out Workspace;
      P         : in out Progress;
      Tolerance : Small_Number)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
       and then P.Chances = P.Chances'Old
   is
      Is_Flat            : Boolean;
      Unused_R, Unused_K : Dimension;
      Unused_Stop        : Number;
      Reach, Step        : Number;
   begin
      Set_Slopes (Model, Work, 0.0, P.Noise);
      Factor_Free (Work);
      Set_Row_Prices (Model.Linear, Work.Core);
      Set_True_Prices (Model.Linear, Work.Core);
      Set_Own_Slopes (Work);
      --  No step takes back a slope along a way without curvature. It is a
      --  rounding error too, and no reason to leave the others as they are.
      Set_Direction (Work, 1.0, Is_Flat, Reach);
      Set_Basic_Way (Work.Core);
      Choose_Stop
        (Work.Core, False, Tolerance, Unused_R, Unused_K, Unused_Stop, Step);
      if not Is_Flat and then Reach <= Step then
         Take_Step (Work, Reach);
         Set_Slopes (Model, Work, Clamp (Reach * Way_Sizes (Work)), P.Noise);
      end if;
   end Polish;

   --  What the method does next: it ends, looks at the prices again, computes
   --  values and prices anew, or goes along a way that lowers the objective.
   type Action is (Stop, Look_Again, Polish_Values, Go);

   --  Frees the column outside the basis that improves the objective most;
   --  Is_Done if there is none.
   procedure Free_Best_Column
     (Work      : in out Workspace;
      Bland     : Boolean;
      Tolerance : Small_Number;
      Is_Done   : out Boolean)
   with
     Global => null,
     Pre    => Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Q            : Dimension;
      Unused_Rises : Boolean;
   begin
      for I in 1 .. Work.Num_Free loop
         Work.Core.Price (Work.Free (I)) := 0.0;
      end loop;
      Choose_Column (Work.Core, Bland, Tolerance, Q, Unused_Rises);
      Is_Done := Q = 0;
      if not Is_Done then
         Join (Work, Q);
      end if;
   end Free_Best_Column;

   --  Looks at the prices from Q and A themselves when nothing lowers the
   --  objective any more. Next is Stop if they say the same; then Row_Price
   --  are the multipliers. It is Look_Again after Set_Shifts has changed the
   --  costs, and Go if there is a way down after all. Corrections counts the
   --  ways that only the free variables need; what four of them have left is a
   --  rounding error. Gap is how much the proof of an optimum may lose,
   --  relative to the objective.
   procedure Look_Closely
     (Model       : Quadratic_Problem;
      Work        : in out Workspace;
      Gap         : Tolerance_Value;
      Zero        : Small_Number;
      Bland       : Boolean;
      Corrections : in out Correction_Count;
      Next        : out Action)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work)
   is
      Objective  : constant Number := Clamp
        (Certificates.Objective_Of (Model, Work.X) * Work.Core.Cost_Scale);
      Is_Changed : Boolean;
      Is_Done    : Boolean;
   begin
      Set_Row_Prices (Model.Linear, Work.Core);
      Set_True_Prices (Model.Linear, Work.Core);
      Set_Shifts
        (Work.Core,
         Gap * Long_Float'Max (Work.Core.Cost_Scale, abs Objective),
         Zero, Is_Changed);
      if Is_Changed then
         Set_Basic_Costs (Work.Core);
         Set_Prices (Work.Core);
         Next := Look_Again;
         return;
      end if;
      Set_Own_Slopes (Work);
      if Corrections < Correction_Count'Last
        and then not Is_Settled (Work, 0.0)
      then
         Corrections := Corrections + 1;
         Next := Go;
      else
         Corrections := 0;
         Free_Best_Column (Work, Bland, 0.0, Is_Done);
         Next := (if Is_Done then Stop else Go);
      end if;
   end Look_Closely;

   --  Ends a step at the bound Stop of column K or of the variable of row R:
   --  this column is not free any more, or a free one takes the place of the
   --  row. Is_Stuck if no free column has a pivot for that.
   procedure End_Step
     (Model    : Quadratic_Problem;
      Work     : in out Workspace;
      P        : in out Progress;
      R, K     : Dimension;
      Stop     : Number;
      Is_Stuck : out Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work)
       and then R <= Work.Num_Rows and then K <= Work.Num_Vars,
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
   is
      Q : Dimension;
   begin
      Is_Stuck := False;
      if K /= 0 then
         Stop_Column (Work.Core, K, Stop);
         Drop (Work, K);
      elsif R /= 0 then
         Choose_Partner (Work, R, Q);
         if Q = 0 then
            Is_Stuck := True;
            return;
         end if;
         Swap (Work.Core, R, Q, Stop);
         Exchange_Hessian (Work, R, Q);
         Drop (Work, Q);
         if Work.Core.Pivots >= Refresh_Interval (Work.Core) then
            Renew (Model, Work, P);
         end if;
      end if;
   end End_Step;

   --  Chooses what comes next: a step, in which case P.Here says which slopes
   --  count as zero in it, or one of the other actions. If it is Stop,
   --  Row_Price are the multipliers for the point X; with no chance left to
   --  look closely, they are those that Polish has found.
   procedure Look_Around
     (Model : Quadratic_Problem;
      Work  : in out Workspace;
      P     : in out Progress;
      Gap   : Tolerance_Value;
      Next  : out Action)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
       and then P.Is_Chosen = (Next = Go)
       and then P.Is_Fresh = P.Is_Fresh'Old
       and then P.Chances <= P.Chances'Old
       and then (if Next = Look_Again then P.Chances < P.Chances'Old)
       and then (if Next = Polish_Values then not P.Is_Fresh
                   or else P.Chances < P.Chances'Old)
   is
      Bland   : constant Boolean := P.Idle > Patience;
      Is_Done : Boolean;
   begin
      Next := Go;
      P.Here := Long_Float'Max (Work.Least_Slope, P.Noise);
      if P.Settled >= Enough * Work.Num_Free
        or else Is_Settled (Work, P.Here)
      then
         P.Settled := 0;
         Free_Best_Column (Work, Bland, P.Here, Is_Done);
         if Is_Done then
            Next := (if P.Is_Fresh then Stop else Polish_Values);
         end if;
      end if;
      if Next = Stop and then P.Chances > 0 then
         P.Chances := P.Chances - 1;
         Look_Closely (Model, Work, Gap, P.Here, Bland, P.Corrections, Next);
         P.Here := 0.0;
      end if;
      P.Is_Chosen := Next = Go;
   end Look_Around;

   --  Moves the free variables by Step along their way, and the slopes with
   --  them. Reach is Limit if a flat way has no end.
   procedure Move_Along
     (Model       : Quadratic_Problem;
      Work        : in out Workspace;
      P           : in out Progress;
      Is_Flat     : Boolean;
      Reach, Step : Number)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
   is
   begin
      P.Idle :=
        (if Step > 1.0E-12 then 0 else Natural'Min (P.Idle, Patience) + 1);
      if not Is_Flat then
         Take_Step (Work, Step);
      else
         --  What H says of the curvature along this way is a rounding error,
         --  which a long step would turn into a slope. If Q has no curvature
         --  there either (Set_Reach), the slopes stay the same.
         Advance (Work.Core, Step);
         if Reach < Limit then
            Set_Slopes
              (Model, Work, Clamp (Step * Way_Sizes (Work)), P.Noise);
         end if;
      end if;
   end Move_Along;

   --  A step of the free variables towards their lowest point, as far as the
   --  bounds allow. Ending is Unbounded if it has no end, and Failed if no
   --  free variable can take the place of the one that stops it; else it is
   --  Stopped, which means nothing here.
   procedure Make_Step
     (Model     : Quadratic_Problem;
      Work      : in out Workspace;
      P         : in out Progress;
      Tolerance : Small_Number;
      Ending    : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work),
     Post   => Is_Workspace (Work) and then P.Stage = P.Stage'Old
   is
      Is_Flat  : Boolean;
      Is_Stuck : Boolean;
      R, K     : Dimension;
      Reach    : Number;
      Bound    : Number;
      Step     : Number;
   begin
      P.Is_Chosen := False;
      P.Is_Fresh := False;
      Ending := Stopped;
      Prepare_Basis (Model, Work, P);
      Factor_Free (Work);
      Set_Direction (Work, P.Here, Is_Flat, Reach);
      Set_Basic_Way (Work.Core);
      Is_Flat := Is_Flat or else Is_Nearly_Flat (Work, Reach);
      if Is_Flat then
         Set_Reach (Model, Work, Reach);
      end if;
      Choose_Stop
        (Work.Core, P.Idle > Patience, Tolerance, R, K, Bound, Step);
      if Reach < Limit and then Reach <= Step then
         Step := Reach;
         R := 0;
         K := 0;
         P.Settled := Natural'Min (P.Settled, Enough * Index'Last)
           + (if Is_Flat then 1 else Work.Num_Free);
      elsif R = 0 and then K = 0 then
         Ending := Unbounded;
         return;
      else
         P.Settled := 0;
      end if;
      Move_Along (Model, Work, P, Is_Flat, Reach, Step);
      End_Step (Model, Work, P, R, K, Bound, Is_Stuck);
      if Is_Stuck then
         Ending := Failed;
      end if;
   end Make_Step;

   --  From a feasible point to the lowest one that the free variables can
   --  reach, again and again: a variable that comes to a bound on the way
   --  stays there, and one that would lower the objective by leaving its bound
   --  becomes free.
   procedure Descend
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      P              : in out Progress;
      Tolerance      : Small_Number;
      Gap            : Tolerance_Value;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work)
       and then Count <= Max_Iterations,
     Post   => Is_Workspace (Work) and then Count <= Max_Iterations
       and then P.Stage = P.Stage'Old
   is
      Next       : Action;
      Is_Outside : Boolean;
   begin
      loop
         pragma Loop_Invariant (Is_Workspace (Work));
         pragma Loop_Invariant (Count <= Max_Iterations);
         pragma Loop_Invariant (P.Stage = P.Stage'Loop_Entry);
         pragma Loop_Variant
           (Increases => Count, Decreases => P.Chances,
            Increases => P.Is_Fresh);

         Next := Go;
         if not P.Is_Chosen then
            Look_Around (Model, Work, P, Gap, Next);
         end if;
         case Next is
            when Stop =>
               Ending := Optimal;
               return;

            when Look_Again =>
               null;

            when Polish_Values =>
               Polish (Model, Work, P, Tolerance);
               Set_Distance_Costs (Work.Core, Tolerance, Is_Outside);
               if Is_Outside then
                  Ending := Failed;
                  return;
               end if;
               P.Settled := Enough * Work.Num_Free;
               P.Is_Fresh := True;

            when Go =>
               if Count = Max_Iterations then
                  Ending := Stopped;
                  return;
               end if;
               Count := Count + 1;
               Make_Step (Model, Work, P, Tolerance, Ending);
               if Ending /= Stopped then
                  return;
               end if;
         end case;
      end loop;
   end Descend;

   --  Goes to a feasible point with the simplex method, and from there to the
   --  best one, or goes on where the last Run stopped. If the end is Optimal,
   --  X is the point, and Row_Price are the multipliers for it. If it is
   --  Unbounded, the way of the values is the one that has no end.
   procedure Run
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      Tolerance      : Small_Number;
      Gap            : Tolerance_Value;
      Max_Iterations : Natural;
      Count          : in out Natural;
      Ending         : out Outcome)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work)
       and then Count <= Max_Iterations,
     Post   => Is_Workspace (Work) and then Count <= Max_Iterations
       and then Is_Stopped (Work) = (Ending = Stopped)
   is
      P : Progress := Work.Now;
   begin
      if P.Stage = At_Start then
         P := (Stage => To_A_Point, others => <>);
         Work.Core.Now := (others => <>);
      end if;
      Ending := Optimal;
      if P.Stage = To_A_Point then
         Find_Point
           (Model.Linear, Work.Core, Tolerance, Max_Iterations, Count, Ending);
         if Ending = Optimal then
            P :=
              (Stage   => To_The_Best,
               Chances => Work.Num_Vars + Work.Num_Rows,
               others  => <>);
            Work.Core.Shift := [others => 0.0];
            Show_Point (Model.Linear, Work.Core, Work.First);
            Load (Model, Work, P.Noise);
         end if;
      end if;
      if Ending = Optimal then
         Descend
           (Model, Work, P, Tolerance, Gap, Max_Iterations, Count, Ending);
      end if;
      if Ending /= Stopped then
         P.Stage := At_Start;
      end if;
      Work.Now := P;
   end Run;

   --  After a stop: the point that the method has got to, if it is feasible
   procedure Show_Progress
     (Model     : Quadratic_Problem;
      Work      : Workspace;
      Result    : in out Solve_Result;
      Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Dictionary (Work.Core)
       and then Same_Shape (Model.Linear, Result),
     Post   => Result.Status in Feasible_Suboptimal | Iteration_Limit
       and then Result.Iterations = Result.Iterations'Old
       and then Is_Proved (Model, Result, Tolerance)
   is
      Count : constant Natural := Result.Iterations;
   begin
      Result.Status := Iteration_Limit;
      if Work.Now.Stage = To_The_Best then
         Show_Point (Model.Linear, Work.Core, Result.X);
         Result.Objective := Certificates.Objective_Of (Model, Result.X);
         Result.Dual_Bound := Unknown_Bound (Model.Linear.Sense);
         Result.Status := Feasible_Suboptimal;
         if not Is_Proved (Model, Result, Tolerance) then
            Clear (Result, Iteration_Limit, Count);
         end if;
      end if;
   end Show_Progress;

   --  The basis of the rows
   procedure Start (Model : Quadratic_Problem; D : in out Dictionary)
   with
     Global => null,
     Pre    => Same_Size (Model.Linear, D),
     Post   => Is_Dictionary (D)
   is
   begin
      Set_Scales (Model, D);
      Tableau.Start (Model.Linear, D);
   end Start;

   --  Optimizes from the dictionary in Work and checks the answer. If that
   --  fails, or if rounding misled the method, the dictionary is computed
   --  again and the method goes on from there with another tolerance. If the
   --  last call stopped, the first pass is what was left of its last one. For
   --  a way without an end, see Optimize in Optimization.LP.
   procedure Optimize
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      Result         : in out Solve_Result;
      Max_Iterations : Natural;
      Tolerance      : Tolerances)
   with
     Global => null,
     Pre    => Same_Size (Model, Work) and then Is_Workspace (Work)
       and then Same_Shape (Model.Linear, Result),
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit)
   is
      Ending : Outcome;
      Count  : Natural := 0;
   begin
      Work.Core.Col_Noise := Col_Noise (Tolerance);
      for Pass in Work.Pass .. Passes loop
         pragma Loop_Invariant (Is_Workspace (Work));
         pragma Loop_Invariant (Count <= Max_Iterations);
         Work.Pass := Pass;
         Work.Dust :=
           (case Pass is
               when 1 => 1.0E-14, when 2 => 0.0, when 3 => 1.0E-12,
               when others => 1.0E-14);
         Work.Least_Slope :=
           (if Pass = 1 then Pass_Tolerance (1, Tolerance) else 0.0);
         Run
           (Model, Work, Pass_Tolerance (Pass, Tolerance), Tolerance.Gap,
            Max_Iterations, Count, Ending);
         Keep_Values (Work.Core);
         Clear (Result, Numerical_Difficulties, Count);
         case Ending is
            when Optimal =>
               Result.X := Work.X;
               Get_Multipliers
                 (Work.Core, 1.0 / Work.Core.Cost_Scale, Result.Row_Dual);
               Certificates.Certify (Model, Result, Tolerance);
               if Result.Status = Optimal_Verified then
                  return;
               end if;

            when Infeasible =>
               Get_Multipliers (Work.Core, 1.0, Result.Farkas);
               Result.Status := Infeasible_Verified;
               if Certificates.Verify_Infeasible
                    (Model.Linear, Result, Tolerance)
               then
                  return;
               end if;

            when Unbounded =>
               Get_Ray (Model.Linear, Work.Core, Result.Ray);
               Get_Point (Model.Linear, Work.Core, Result.X);
               Result.Status := Unbounded_Verified;
               if Certificates.Verify_Unbounded
                    (Model, Result.X, Result.Ray, Tolerance)
               then
                  return;
               end if;
               Result.X := Work.First;
               if Certificates.Verify_Unbounded
                    (Model, Result.X, Result.Ray, Tolerance)
               then
                  return;
               end if;

            when Stopped =>
               Show_Progress (Model, Work, Result, Tolerance);
               return;

            when Failed =>
               null;
         end case;
         if Ending = Unbounded
           and then not Certificates.Verify_Feasible
                          (Model.Linear, Work.First, Tolerance.Primal)
         then
            Start (Model, Work.Core);
         else
            Refactor (Model.Linear, Work.Core);
         end if;
      end loop;
      Clear (Result, Numerical_Difficulties, Count);
   end Optimize;

   --  From the dictionary in Work, or from that of the rows
   procedure Begin_Anew
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural;
      Tolerance      : Tolerances;
      Keep_Basis     : Boolean)
   with
     Global => null,
     Pre    => Same_Size (Model, Work)
       and then Result.Num_Vars = Model.Linear.Num_Vars
       and then Result.Num_Rows = Model.Linear.Num_Rows,
     Post   => Result.Iterations <= Max_Iterations
       and then Is_Proved (Model, Result, Tolerance)
       and then Is_Stopped (Work)
                  = (Result.Status in Feasible_Suboptimal | Iteration_Limit)
   is
      Is_Bent : Boolean;
   begin
      Clear (Result, Invalid_Model, 0);
      Work.Pass := 1;
      Work.Now := (others => <>);
      if not Is_Valid (Model) then
         return;
      end if;
      if not Keep_Basis or else not Work.Core.Is_Loaded
        or else not Is_Dictionary (Work.Core)
      then
         Start (Model, Work.Core);
      end if;
      Find_Bend
        (Model.Q, Work.Core.Col_Scale, Work.L, Work.Free, Work.Part,
         Result.Ray, Is_Bent);
      if Is_Bent and then Certificates.Verify_Nonconvex (Model, Result.Ray)
      then
         Result.Status := Nonconvex_Objective;
         return;
      end if;
      Work.Num_Free := 0;
      Work.Num_Factored := 0;
      Optimize (Model, Work, Result, Max_Iterations, Tolerance);
   end Begin_Anew;

   procedure Solve
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Begin_Anew
        (Model, Work, Result, Max_Iterations, Tolerance, Keep_Basis => False);
   end Solve;

   procedure Solve_Again
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      Begin_Anew
        (Model, Work, Result, Max_Iterations, Tolerance, Keep_Basis => True);
   end Solve_Again;

   procedure Continue
     (Model          : Quadratic_Problem;
      Work           : in out Workspace;
      Result         : out Solve_Result;
      Max_Iterations : Natural := 10_000;
      Tolerance      : Types.Tolerances := Types.Default_Tolerances)
   is
   begin
      if Is_Stopped (Work) and then Is_Workspace (Work)
        and then Is_Valid (Model)
      then
         Clear (Result, Invalid_Model, 0);
         Optimize (Model, Work, Result, Max_Iterations, Tolerance);
      else
         Solve_Again (Model, Work, Result, Max_Iterations, Tolerance);
      end if;
   end Continue;

end Optimization.QP;
