pragma Ada_2022;
pragma Assertion_Policy (Ghost => Ignore);

with Optimization.Spec.Flow;
with Optimization.Spec.Lemmas;

package body Optimization.Spec.Mixed.Lemmas
  with SPARK_Mode
is
   use Optimization.Spec.Flow;
   use Optimization.Spec.Lemmas;

   procedure Lemma_Next (A, B : Valid_Big_Integer; X : Real)
   with
     Global => null,
     Pre    => To_Big_Real (A) < X + 1.0 and then X <= To_Big_Real (B),
     Post   => A <= B and then To_Big_Real (A) <= To_Big_Real (B)
   is
   begin
      pragma Assert (To_Big_Real (B + 1) = To_Big_Real (B) + 1.0);
      pragma Assert (To_Big_Real (A) < To_Big_Real (B + 1));
      pragma Assert (A < B + 1);
   end Lemma_Next;

   --  In the proofs below, both sides of an equality are named first: the
   --  provers get a call on one side of "=" in a form that they cannot use.

   procedure Lemma_Whole (X : Long_Float)
   with
     Global => null,
     Pre    => abs X <= 2.0 ** 62 and then Is_Whole (X),
     Post   => Exact (X) = To_Big_Real (Big (Int64 (X)))
   is
      F : constant Long_Float := Long_Float'Floor (X);
      R : constant Real := Exact (F);
      I : constant Valid_Big_Integer := Big (Int64 (F));
      S : constant Real := To_Big_Real (I);
   begin
      pragma Assert (R = S);
      pragma Assert (Exact (X) = Exact (F));
      pragma Assert (Int64 (X) = Int64 (F));
   end Lemma_Whole;

   --  Whole numbers up to 2 ** 52 have exact neighbours.
   procedure Lemma_Neighbours (X : Long_Float)
   with
     Global => null,
     Pre    => abs X <= 2.0 ** 52 and then Is_Whole (X),
     Post   => Exact (X + 1.0) = Exact (X) + 1.0
       and then Exact (X - 1.0) = Exact (X) - 1.0
       and then Is_Whole (X + 1.0) and then Is_Whole (X - 1.0)
   is
      I     : constant Int64 := Int64 (X);
      Above : constant Real := Exact (Long_Float (I + 1));
      Below : constant Real := Exact (Long_Float (I - 1));
      Here  : constant Real := To_Big_Real (Big (I));
      Next  : constant Real := To_Big_Real (Big (I) + 1);
      Last  : constant Real := To_Big_Real (Big (I) - 1);
   begin
      Lemma_Whole (X);
      pragma Assert (Long_Float (I) = X);
      pragma Assert (Long_Float (I + 1) = Long_Float (I) + 1.0);
      pragma Assert (Long_Float (I + 1) = X + 1.0);
      pragma Assert (Long_Float (I - 1) = Long_Float (I) - 1.0);
      pragma Assert (Long_Float (I - 1) = X - 1.0);
      pragma Assert (Big (I + 1) = Big (I) + 1);
      pragma Assert (Big (I - 1) = Big (I) - 1);
      pragma Assert (Above = Next);
      pragma Assert (Below = Last);
      pragma Assert (Next = Here + 1.0);
      pragma Assert (Last = Here - 1.0);
   end Lemma_Neighbours;

   procedure Lemma_Ceiling_Whole (X : Long_Float)
   with
     Global => null,
     Post   => Is_Whole (Long_Float'Ceiling (X))
       and then Is_Whole (Long_Float'Floor (X))
   is
   begin
      null;
   end Lemma_Ceiling_Whole;

   procedure Lemma_Large (X : Long_Float)
   with
     Global => null,
     Pre    => abs X >= 2.0 ** 52,
     Post   => Long_Float'Ceiling (X) = X and then Long_Float'Floor (X) = X
   is
   begin
      null;
   end Lemma_Large;

   --  Rounding goes to the nearest whole number on that side.
   procedure Lemma_Nearest (X : Long_Float)
   with
     Global => null,
     Pre    => abs X < 2.0 ** 52,
     Post   => Exact (Long_Float'Ceiling (X)) - 1.0 < Exact (X)
       and then Exact (X) < Exact (Long_Float'Floor (X)) + 1.0
   is
      C : constant Long_Float := Long_Float'Ceiling (X);
      F : constant Long_Float := Long_Float'Floor (X);
   begin
      pragma Assert (abs C <= 2.0 ** 52 and then abs F <= 2.0 ** 52);
      Lemma_Ceiling_Whole (X);
      Lemma_Neighbours (C);
      Lemma_Neighbours (F);
      pragma Assert (C - 1.0 < C and then F < F + 1.0);
      pragma Assert (if X <= C - 1.0 then C <= C - 1.0);
      pragma Assert (if F + 1.0 <= X then F + 1.0 <= F);
      pragma Assert (C - 1.0 < X and then X < F + 1.0);
   end Lemma_Nearest;

   procedure Lemma_Round (X : Long_Float; N : Valid_Big_Integer) is
      C : constant Long_Float := Long_Float'Ceiling (X);
      F : constant Long_Float := Long_Float'Floor (X);
      V : constant Real := To_Big_Real (N);
   begin
      if abs X < 2.0 ** 52 then
         pragma Assert (abs C <= 2.0 ** 52 and then abs F <= 2.0 ** 52);
         Lemma_Ceiling_Whole (X);
         Lemma_Nearest (X);
         Lemma_Whole (C);
         Lemma_Whole (F);
         if V >= Exact (X) then
            Lemma_Next (Big (Int64 (C)), N, Exact (X));
         end if;
         if V <= Exact (X) then
            Lemma_Next (N, Big (Int64 (F)), Exact (F));
         end if;
      else
         Lemma_Large (X);
      end if;
   end Lemma_Round;

   procedure Lemma_Split (Split : Long_Float; N : Valid_Big_Integer) is
      S : constant Valid_Big_Integer := Big (Int64 (Split));
   begin
      Lemma_Whole (Split);
      Lemma_Neighbours (Split);
      if N > S then
         Lemma_Next (S, N - 1, To_Big_Real (S));
         pragma Assert (To_Big_Real (N) = To_Big_Real (N - 1) + 1.0);
      else
         pragma Assert (To_Big_Real (N) <= To_Big_Real (S));
      end if;
   end Lemma_Split;

   -----------------------------
   -- The value of a solution --
   -----------------------------

   procedure Lemma_Same_Arithmetic (A, B : Valid_Big_Integer)
   with
     Global => null,
     Post   => To_Big_Real (A + B) = To_Big_Real (A) + To_Big_Real (B)
       and then To_Big_Real (A * B) = To_Big_Real (A) * To_Big_Real (B)
       and then To_Big_Real (0 - A) = 0.0 - To_Big_Real (A)
   is
   begin
      null;
   end Lemma_Same_Arithmetic;

   --  The first terms of the value, as whole numbers
   function Whole_Term
     (Model : Mixed_Problem; P : Point; J : Index) return Valid_Big_Integer
   is
     (if not Model.Is_Integer (J) then 0
      elsif Model.Linear.Sense = Minimize
      then Big (Int64 (Model.Linear.Cost (J))) * P.Whole (J)
      else 0 - Big (Int64 (Model.Linear.Cost (J))) * P.Whole (J))
   with
     Global => null,
     Pre    => J <= Model.Num_Vars and then J <= P.Num_Vars;

   function Whole_Value
     (Model : Mixed_Problem; P : Point; Last : Natural)
      return Valid_Big_Integer
   is
     (if Last = 0 then 0
      else Whole_Value (Model, P, Last - 1) + Whole_Term (Model, P, Last))
   with
     Global => null,
     Pre    => Last <= Model.Num_Vars and then Last <= P.Num_Vars,
     Subprogram_Variant => (Decreases => Last);

   procedure Lemma_Whole_Term (Model : Mixed_Problem; P : Point; J : Index)
   with
     Global => null,
     Pre    => Is_Solution (Model, P) and then J <= Model.Num_Vars
       and then
         (if Model.Is_Integer (J) then Is_Whole (Model.Linear.Cost (J))
          else Model.Linear.Cost (J) = 0.0),
     Post   => Min_Cost (Model.Linear) (J) * P.X (J)
       = To_Big_Real (Whole_Term (Model, P, J))
   is
      C : constant Real := Exact (Model.Linear.Cost (J));
      N : constant Valid_Big_Integer := Big (Int64 (Model.Linear.Cost (J)));
   begin
      if Model.Is_Integer (J) then
         Lemma_Whole (Model.Linear.Cost (J));
         Lemma_Same_Arithmetic (N, P.Whole (J));
         Lemma_Same_Arithmetic (N * P.Whole (J), 0);
         pragma Assert (C * P.X (J) = To_Big_Real (N * P.Whole (J)));
         pragma Assert ((0.0 - C) * P.X (J) = 0.0 - C * P.X (J));
      else
         pragma Assert (C = 0.0);
         pragma Assert (Min_Cost (Model.Linear) (J) = 0.0);
      end if;
   end Lemma_Whole_Term;

   procedure Theorem_Whole_Value
     (Model : Mixed_Problem; P : Point; Bound : Finite_Float)
   is
      C : constant Real_Vector := Min_Cost (Model.Linear);
   begin
      for J in 1 .. Model.Num_Vars loop
         Lemma_Whole_Term (Model, P, J);
         Lemma_Same_Arithmetic
           (Whole_Value (Model, P, J - 1), Whole_Term (Model, P, J));
         pragma Loop_Invariant
           (Dot (C, P.X, J) = To_Big_Real (Whole_Value (Model, P, J)));
      end loop;
      Lemma_Round (Bound, Whole_Value (Model, P, Model.Num_Vars));
   end Theorem_Whole_Value;

   --  A product of a cost and a value
   procedure Lemma_Product_Size (C, X : Real)
   with
     Global => null,
     Pre    => abs C <= 1.0E15 and then abs X <= 1.1E30,
     Post   => C * X >= -1.1E45
   is
   begin
      Lemma_Times_Monotonic (abs C, 1.0E15, abs X);
      Lemma_Times_Monotonic (abs X, 1.1E30, 1.0E15);
      pragma Assert (abs C * abs X <= 1.1E45);
      pragma Assert (C * X >= 0.0 - abs C * abs X);
   end Lemma_Product_Size;

   procedure Lemma_Least_Value (Model : Mixed_Problem; P : Point) is
      C : constant Real_Vector := Min_Cost (Model.Linear);
   begin
      for J in 1 .. Model.Num_Vars loop
         pragma Assert (Within (P.X (J), Model.Linear.Lower (J),
                                Model.Linear.Upper (J), 0.0));
         pragma Assert (P.X (J) >= Exact (Model.Linear.Lower (J)));
         pragma Assert (P.X (J) <= Exact (Model.Linear.Upper (J)));
         pragma Assert (abs P.X (J) <= 1.1E30);
         pragma Assert (abs C (J) <= 1.0E15);
         Lemma_Product_Size (C (J), P.X (J));
         pragma Loop_Invariant
           (Dot (C, P.X, J) >= 0.0 - To_Real (J) * 1.1E45);
      end loop;
      pragma Assert (To_Real (Model.Num_Vars) * 1.1E45 <= 1.0E52);
      pragma Assert (Exact (Finite_Float'First) <= -1.0E52);
   end Lemma_Least_Value;

   --  The same for a row, with the numbers that the floats stand for

   function Whole_Product
     (Model : Mixed_Problem; X : Vector; I, J : Index) return Valid_Big_Integer
   is
     (if Model.Is_Integer (J)
      then Big (Int64 (Model.Linear.A (I, J))) * Big (Int64 (X (J))) else 0)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then I <= Model.Num_Rows and then J <= Model.Num_Vars
       and then (if Model.Is_Integer (J) then abs X (J) <= Max_Integer);

   function Whole_Sum
     (Model : Mixed_Problem; X : Vector; I : Index; Last : Natural)
      return Valid_Big_Integer
   is
     (if Last = 0 then 0
      else Whole_Sum (Model, X, I, Last - 1)
             + Whole_Product (Model, X, I, Last))
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then I <= Model.Num_Rows and then Last <= Model.Num_Vars
       and then
         (for all J in 1 .. Model.Num_Vars =>
            (if Model.Is_Integer (J) then abs X (J) <= Max_Integer)),
     Subprogram_Variant => (Decreases => Last);

   procedure Lemma_Whole_Product
     (Model : Mixed_Problem; X : Vector; I, J : Index)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then I <= Model.Num_Rows and then J <= Model.Num_Vars
       and then Is_Whole (Model.Linear.A (I, J))
       and then
         (if Model.Is_Integer (J)
          then Is_Whole (X (J)) and then abs X (J) <= Max_Integer
          else Model.Linear.A (I, J) = 0.0),
     Post   => Exact (Model.Linear.A (I, J)) * Exact (X (J))
       = To_Big_Real (Whole_Product (Model, X, I, J))
   is
   begin
      if Model.Is_Integer (J) then
         Lemma_Whole (Model.Linear.A (I, J));
         Lemma_Whole (X (J));
         Lemma_Same_Arithmetic
           (Big (Int64 (Model.Linear.A (I, J))), Big (Int64 (X (J))));
      else
         pragma Assert (Exact (Model.Linear.A (I, J)) = 0.0);
      end if;
   end Lemma_Whole_Product;

   --  A bound with a leeway of less than one is not large.
   procedure Lemma_Small_Bound
     (Bound : Bound_Float; Terms : Real; Tolerance : Tolerances)
   with
     Global => null,
     Pre    => Terms >= 0.0
       and then Close_Give (Bound, Terms, Tolerance) < 1.0,
     Post   => abs Bound <= 2.0 ** 52
   is
      Least : constant Real := Exact (Tolerance_Value'First);
      Size  : constant Real := Terms + abs Exact (Bound);
   begin
      Lemma_Times_Monotonic (Least, Exact (Tolerance.Rounding), Size);
      Lemma_Times_Monotonic (abs Exact (Bound), Size, Least);
      pragma Assert (Least * abs Exact (Bound) < 1.0);
      if abs Bound > 2.0 ** 52 then
         Lemma_Times_Monotonic (Exact (2.0 ** 52), abs Exact (Bound), Least);
         pragma Assert (False);
      end if;
   end Lemma_Small_Bound;

   procedure Theorem_Whole_Row
     (Model : Mixed_Problem; X : Vector; I : Index; Tolerance : Tolerances)
   is
      V     : constant Real_Vector := Exact (X);
      Size  : constant Real := Row_Size (Model.Linear.A, I, V, V'Last);
      Value : constant Real := Row_Product (Model.Linear.A, I, V, V'Last);
      Low   : constant Bound_Float := Model.Linear.Row_Min (I);
      High  : constant Bound_Float := Model.Linear.Row_Max (I);
      Sum   : Valid_Big_Integer;
   begin
      for J in 1 .. Model.Num_Vars loop
         Lemma_Whole_Product (Model, X, I, J);
         Lemma_Same_Arithmetic
           (Whole_Sum (Model, X, I, J - 1), Whole_Product (Model, X, I, J));
         pragma Assert (V (J) = Exact (X (J)));
         pragma Loop_Invariant
           (Row_Product (Model.Linear.A, I, V, J)
              = To_Big_Real (Whole_Sum (Model, X, I, J)));
      end loop;
      Sum := Whole_Sum (Model, X, I, Model.Num_Vars);
      pragma Assert (Value = To_Big_Real (Sum));
      if Has_Upper (High) then
         Lemma_Small_Bound (High, Size, Tolerance);
         Lemma_Whole (High);
         Lemma_Next (Sum, Big (Int64 (High)), Exact (High));
         pragma Assert (Value <= Exact (High));
      end if;
      if Has_Lower (Low) then
         Lemma_Small_Bound (Low, Size, Tolerance);
         Lemma_Whole (Low);
         Lemma_Next (Big (Int64 (Low)), Sum, Value);
         pragma Assert (Value >= Exact (Low));
      end if;
   end Theorem_Whole_Row;

   -----------
   -- Nodes --
   -----------

   procedure Lemma_Same_Row
     (A, B : Matrix; I : Positive; X : Real_Vector; Last : Natural)
   with
     Global => null,
     Pre    => A'First (2) = 1 and then B'First (2) = 1 and then X'First = 1
       and then I in A'Range (1) and then I in B'Range (1)
       and then Last <= A'Last (2) and then Last <= B'Last (2)
       and then Last <= X'Last
       and then (for all J in 1 .. Last => A (I, J) = B (I, J)),
     Post   => Row_Product (A, I, X, Last) = Row_Product (B, I, X, Last)
   is
   begin
      for J in 1 .. Last loop
         pragma Loop_Invariant
           (Row_Product (A, I, X, J) = Row_Product (B, I, X, J));
      end loop;
   end Lemma_Same_Row;

   procedure Lemma_Same_Dot (C, D, X : Real_Vector; Last : Natural)
   with
     Global => null,
     Pre    => C'First = 1 and then D'First = 1 and then X'First = 1
       and then Last <= C'Last and then Last <= D'Last
       and then Last <= X'Last
       and then (for all J in 1 .. Last => C (J) = D (J)),
     Post   => Dot (C, X, Last) = Dot (D, X, Last)
   is
   begin
      for J in 1 .. Last loop
         pragma Loop_Invariant (Dot (C, X, J) = Dot (D, X, J));
      end loop;
   end Lemma_Same_Dot;

   --  What satisfies the constraints exactly does so within Tolerance.
   procedure Lemma_Within
     (Value : Real; Lower, Upper : Bound_Float; Tolerance : Real)
   with
     Global => null,
     Pre    => Tolerance >= 0.0 and then Within (Value, Lower, Upper, 0.0),
     Post   => Within (Value, Lower, Upper, Tolerance)
   is
      L : constant Real := Size_Of (Lower);
      U : constant Real := Size_Of (Upper);
   begin
      pragma Assert (L >= 0.0);
      pragma Assert (U >= 0.0);
      Lemma_Times_Monotonic (0.0, Tolerance, L);
      Lemma_Times_Monotonic (0.0, Tolerance, U);
   end Lemma_Within;

   procedure Lemma_In_Node
     (Linear, Node : Dense_Problem; X : Real_Vector; Tolerance : Real)
   with
     Global => null,
     Pre    => Is_Node_Of (Linear, Node)
       and then Is_Point (Linear, X)
       and then Is_Feasible (Linear, X, 0.0)
       and then Is_In_Box (Node.Lower, Node.Upper, X)
       and then Tolerance >= 0.0,
     Post   => Is_Feasible (Node, X, Tolerance)
   is
   begin
      for J in 1 .. Node.Num_Vars loop
         pragma Assert (Within (X (J), Node.Lower (J), Node.Upper (J), 0.0));
         Lemma_Within (X (J), Node.Lower (J), Node.Upper (J), Tolerance);
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Within (X (K), Node.Lower (K), Node.Upper (K), Tolerance));
      end loop;
      for I in 1 .. Node.Num_Rows loop
         Lemma_Same_Row (Linear.A, Node.A, I, X, Node.Num_Vars);
         Lemma_Within
           (Row_Product (Node.A, I, X, Node.Num_Vars),
            Node.Row_Min (I), Node.Row_Max (I), Tolerance);
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              Within (Row_Product (Node.A, K, X, Node.Num_Vars),
                      Node.Row_Min (K), Node.Row_Max (K), Tolerance));
      end loop;
   end Lemma_In_Node;

   procedure Theorem_Node
     (Linear, Node : Dense_Problem;
      Answer       : Solution;
      Tolerance    : Tolerances;
      X            : Real_Vector)
   is
   begin
      if Proves_Optimal (Node, Answer, Tolerance) then
         Lemma_In_Node (Linear, Node, X, 0.0);
         Theorem_Optimal (Node, Answer, Tolerance, X);
         Lemma_Same_Dot
           (Min_Cost (Linear), Min_Cost (Node), X, Linear.Num_Vars);
      end if;
      if Proves_Infeasible (Node, Answer.Farkas, Tolerance) then
         Lemma_In_Node (Linear, Node, X, Exact (Tolerance.Primal));
         Theorem_Infeasible (Node, Answer.Farkas, Tolerance, X);
      end if;
   end Theorem_Node;

   procedure Theorem_No_Ray
     (Node : Dense_Problem; X, Ray : Vector; Tolerance : Tolerances)
   is
      C : constant Real_Vector := Min_Cost (Node);
      R : constant Real_Vector := Exact (Ray);
   begin
      if Has_All_Bounds (Node)
        and then Proves_Unbounded (Node, X, Ray, Tolerance)
      then
         pragma Assert (for all J in 1 .. Node.Num_Vars => R (J) = 0.0);
         for J in 1 .. Node.Num_Vars loop
            pragma Loop_Invariant (Dot (C, R, J) = 0.0);
            pragma Loop_Invariant (Dot (Sizes (C), Sizes (R), J) = 0.0);
         end loop;
         pragma Assert (Descent (Node, Ray) = 0.0);
      end if;
   end Theorem_No_Ray;

   -------------------------
   -- Every point at once --
   -------------------------

   --  Each theorem is proved for one point first, by a function: a
   --  quantified expression can call that for all of them.

   function Is_In_Rounded_Box
     (Model : Mixed_Problem; Low, High : Bound_Vector; P : Point)
      return Boolean
   with
     Global => null,
     Pre    => Has_All_Bounds (Model.Linear)
       and then Low'First = 1 and then Low'Last = Model.Num_Vars
       and then High'First = 1 and then High'Last = Model.Num_Vars
       and then
       (for all J in 1 .. Model.Num_Vars =>
          (if Model.Is_Integer (J)
           then Low (J) = Long_Float'Ceiling (Model.Linear.Lower (J))
             and then High (J) = Long_Float'Floor (Model.Linear.Upper (J))
           else Low (J) = Model.Linear.Lower (J)
             and then High (J) = Model.Linear.Upper (J)))
       and then Is_Solution (Model, P),
     Post   => Is_In_Rounded_Box'Result
       and then Is_In_Box (Low, High, P.X)
       and then Value_Of (Model, P) >= Exact (Finite_Float'First)
   is
   begin
      for J in 1 .. Model.Num_Vars loop
         pragma Assert
           (Within (P.X (J), Model.Linear.Lower (J), Model.Linear.Upper (J),
                    0.0));
         pragma Assert (P.X (J) >= Exact (Model.Linear.Lower (J)));
         pragma Assert (P.X (J) <= Exact (Model.Linear.Upper (J)));
         if Model.Is_Integer (J) then
            Lemma_Round (Model.Linear.Lower (J), P.Whole (J));
            Lemma_Round (Model.Linear.Upper (J), P.Whole (J));
         end if;
         pragma Assert (Exact (Low (J)) <= P.X (J));
         pragma Assert (P.X (J) <= Exact (High (J)));
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Exact (Low (K)) <= P.X (K) and then P.X (K) <= Exact (High (K)));
      end loop;
      Lemma_Least_Value (Model, P);
      return True;
   end Is_In_Rounded_Box;

   procedure Theorem_Rounded_Box
     (Model : Mixed_Problem; Low, High : Bound_Vector)
   is
   begin
      if Has_All_Bounds (Model.Linear) then
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
               then Is_In_Rounded_Box (Model, Low, High, P)));
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
               then Is_In_Box (Low, High, P.X)
                 and then Value_Of (Model, P) >= Exact (Finite_Float'First)));
      end if;
   end Theorem_Rounded_Box;

   function Has_Node_Bound
     (Model     : Mixed_Problem;
      Node      : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances;
      P         : Point) return Boolean
   with
     Global => null,
     Pre    => Is_Node_Of (Model.Linear, Node)
       and then Same_Shape (Node, Answer)
       and then Has_All_Bounds (Node)
       and then Proves_Optimal (Node, Answer, Tolerance)
       and then Is_Solution (Model, P)
       and then Is_In_Box (Node.Lower, Node.Upper, P.X),
     Post   => Has_Node_Bound'Result
       and then Value_Of (Model, P)
                  >= Oriented (Model.Linear.Sense, Answer.Dual_Bound)
   is
   begin
      Theorem_Node (Model.Linear, Node, Answer, Tolerance, P.X);
      return True;
   end Has_Node_Bound;

   procedure Theorem_Node_Bound
     (Model     : Mixed_Problem;
      Node      : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances)
   is
   begin
      if Is_Node_Of (Model.Linear, Node)
        and then Has_All_Bounds (Node)
        and then Proves_Optimal (Node, Answer, Tolerance)
      then
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
                 and then Is_In_Box (Node.Lower, Node.Upper, P.X)
               then Has_Node_Bound (Model, Node, Answer, Tolerance, P)));
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
                 and then Is_In_Box (Node.Lower, Node.Upper, P.X)
               then Value_Of (Model, P)
                      >= Oriented (Model.Linear.Sense, Answer.Dual_Bound)));
      end if;
   end Theorem_Node_Bound;

   function Has_Whole_Bound
     (Model : Mixed_Problem; Bound : Finite_Float; P : Point) return Boolean
   with
     Global => null,
     Pre    => Is_Solution (Model, P)
       and then
       (for all J in 1 .. Model.Num_Vars =>
          (if Model.Is_Integer (J) then Is_Whole (Model.Linear.Cost (J))
           else Model.Linear.Cost (J) = 0.0))
       and then Value_Of (Model, P) >= Exact (Bound),
     Post   => Has_Whole_Bound'Result
       and then Value_Of (Model, P) >= Exact (Long_Float'Ceiling (Bound))
   is
   begin
      Theorem_Whole_Value (Model, P, Bound);
      return True;
   end Has_Whole_Bound;

   procedure Theorem_Whole_Bound
     (Model : Mixed_Problem; Low, High : Bound_Vector; Bound : Finite_Float)
   is
   begin
      if (for all J in 1 .. Model.Num_Vars =>
            (if Model.Is_Integer (J) then Is_Whole (Model.Linear.Cost (J))
             else Model.Linear.Cost (J) = 0.0))
        and then
        (for all P in Every_Point =>
           (if Is_Solution (Model, P) and then Is_In_Box (Low, High, P.X)
            then Value_Of (Model, P) >= Exact (Bound)))
      then
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P) and then Is_In_Box (Low, High, P.X)
               then Has_Whole_Bound (Model, Bound, P)));
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P) and then Is_In_Box (Low, High, P.X)
               then Value_Of (Model, P)
                      >= Exact (Long_Float'Ceiling (Bound))));
      end if;
   end Theorem_Whole_Bound;

   function Is_Outside
     (Model     : Mixed_Problem;
      Node      : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances;
      P         : Point) return Boolean
   with
     Global => null,
     Pre    => Is_Node_Of (Model.Linear, Node)
       and then Same_Shape (Node, Answer)
       and then Has_All_Bounds (Node)
       and then Proves_Infeasible (Node, Answer.Farkas, Tolerance)
       and then Is_Solution (Model, P),
     Post   => Is_Outside'Result
       and then not Is_In_Box (Node.Lower, Node.Upper, P.X)
   is
   begin
      if Is_In_Box (Node.Lower, Node.Upper, P.X) then
         Theorem_Node (Model.Linear, Node, Answer, Tolerance, P.X);
      end if;
      return True;
   end Is_Outside;

   procedure Theorem_Empty_Node
     (Model     : Mixed_Problem;
      Node      : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances)
   is
   begin
      if Is_Node_Of (Model.Linear, Node)
        and then Has_All_Bounds (Node)
        and then Proves_Infeasible (Node, Answer.Farkas, Tolerance)
      then
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
               then Is_Outside (Model, Node, Answer, Tolerance, P)));
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
               then not Is_In_Box (Node.Lower, Node.Upper, P.X)));
      end if;
   end Theorem_Empty_Node;

   function Is_Out_Of_Node
     (Model : Mixed_Problem; Node : Dense_Problem; I : Index; P : Point)
      return Boolean
   with
     Global => null,
     Pre    => Is_Node_Of (Model.Linear, Node)
       and then Has_All_Bounds (Node)
       and then I <= Node.Num_Rows and then Is_Out_Of_Reach (Node, I)
       and then Is_Solution (Model, P),
     Post   => Is_Out_Of_Node'Result
       and then not Is_In_Box (Node.Lower, Node.Upper, P.X)
   is
   begin
      if Is_In_Box (Node.Lower, Node.Upper, P.X) then
         Lemma_In_Node (Model.Linear, Node, P.X, 0.0);
         Theorem_Out_Of_Reach (Node, I, P.X);
      end if;
      return True;
   end Is_Out_Of_Node;

   procedure Theorem_Broken_Row
     (Model : Mixed_Problem; Node : Dense_Problem; I : Index)
   is
   begin
      if Is_Node_Of (Model.Linear, Node) and then Has_All_Bounds (Node) then
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
               then Is_Out_Of_Node (Model, Node, I, P)));
         pragma Assert
           (for all P in Every_Point =>
              (if Is_Solution (Model, P)
               then not Is_In_Box (Node.Lower, Node.Upper, P.X)));
      end if;
   end Theorem_Broken_Row;

   function Is_In_A_Half
     (Model : Mixed_Problem; J : Index; Split : Finite_Float; P : Point)
      return Boolean
   with
     Global => null,
     Pre    => J <= Model.Num_Vars and then Model.Is_Integer (J)
       and then abs Split <= Max_Integer and then Is_Whole (Split)
       and then Is_Solution (Model, P),
     Post   => Is_In_A_Half'Result
       and then (P.X (J) <= Exact (Split)
                 or else P.X (J) >= Exact (Split + 1.0))
   is
   begin
      Lemma_Split (Split, P.Whole (J));
      return True;
   end Is_In_A_Half;

   procedure Theorem_Split
     (Model : Mixed_Problem; J : Index; Split : Finite_Float)
   is
   begin
      pragma Assert
        (for all P in Every_Point =>
           (if Is_Solution (Model, P)
            then Is_In_A_Half (Model, J, Split, P)));
      pragma Assert
        (for all P in Every_Point =>
           (if Is_Solution (Model, P)
            then P.X (J) <= Exact (Split)
              or else P.X (J) >= Exact (Split + 1.0)));
   end Theorem_Split;

end Optimization.Spec.Mixed.Lemmas;
