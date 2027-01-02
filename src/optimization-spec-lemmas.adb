pragma Ada_2022;
pragma Assertion_Policy (Ghost => Ignore);

package body Optimization.Spec.Lemmas
  with SPARK_Mode
is
   -----------------------
   -- Products of reals --
   -----------------------

   procedure Lemma_Times_Monotonic (A, B, Factor : Real) is null;

   procedure Lemma_Distributes (A, B, Factor : Real)
   with
     Global => null,
     Post   => (A + B) * Factor = A * Factor + B * Factor
       and then (A - B) * Factor = A * Factor - B * Factor
       and then Factor * (A + B) = Factor * A + Factor * B
       and then Factor * (A - B) = Factor * A - Factor * B;

   procedure Lemma_Distributes (A, B, Factor : Real) is null;

   procedure Lemma_Associates (A, B, C : Real)
   with
     Global => null,
     Post   => (A * B) * C = A * (B * C) and then (A * B) * C = B * (A * C);

   procedure Lemma_Associates (A, B, C : Real) is null;

   procedure Lemma_Same_Product (A, B, Factor : Real)
   with
     Global => null,
     Pre    => A = B,
     Post   => Factor * A = Factor * B;

   procedure Lemma_Same_Product (A, B, Factor : Real) is null;

   procedure Lemma_Size_Of_Product (A, B : Real)
   with
     Global => null,
     Post   => abs (A * B) = abs A * abs B;

   procedure Lemma_Size_Of_Product (A, B : Real) is null;

   procedure Lemma_Scaled_Distance (Factor, Value, Near, Distance : Real) is
   begin
      Lemma_Distributes (Value, Near, Factor);
      Lemma_Size_Of_Product (Factor, Value - Near);
      Lemma_Times_Monotonic (abs (Value - Near), Distance, abs Factor);
   end Lemma_Scaled_Distance;

   procedure Lemma_Sign_Agrees
     (Value, Mid, Rad, Low, Size, Tolerance : Real; Lower, Upper : Bound_Float)
   is
   begin
      Lemma_Times_Monotonic (Low, Size, Tolerance);
      pragma Assert (Value <= Mid + Rad and then Value >= Mid - Rad);
      pragma Assert (if not Has_Lower (Lower) then Value <= Tolerance * Low);
      pragma Assert
        (if not Has_Upper (Upper) then Value >= 0.0 - Tolerance * Low);
   end Lemma_Sign_Agrees;

   procedure Lemma_Is_Still
     (Value, Mid, Rad, Low, Size, Tolerance : Real; Lower, Upper : Bound_Float)
   is
   begin
      Lemma_Times_Monotonic (Low, Size, Tolerance);
      pragma Assert (Value <= Mid + Rad and then Value >= Mid - Rad);
      pragma Assert (if Has_Lower (Lower) then Value >= 0.0 - Tolerance * Low);
      pragma Assert (if Has_Upper (Upper) then Value <= Tolerance * Low);
   end Lemma_Is_Still;

   --------------------------------------
   -- Terms of approximate multipliers --
   --------------------------------------

   --  The factor of D in a function with one slope from zero up, and another
   --  one below
   function Slope (D, Over, Under : Real) return Real is
     (if D >= 0.0 then Over else Under)
   with Global => null;

   procedure Lemma_Two_Slopes (D, Near, Distance, Size, Over, Under : Real)
   with
     Global => null,
     Pre    => abs (D - Near) <= Distance
       and then (if Near + Distance > 0.0 then abs Over <= Size)
       and then (if Near - Distance < 0.0 then abs Under <= Size)
       and then Size >= 0.0,
     Post   => abs (D * Slope (D, Over, Under)
                      - Near * Slope (Near, Over, Under))
       <= Distance * Size
   is
      S : constant Real := Slope (D, Over, Under);
      T : constant Real := Slope (Near, Over, Under);
   begin
      if D = Near then
         pragma Assert (S = T);
         Lemma_Times_Monotonic (0.0, Distance, Size);
      elsif D = 0.0 then
         Lemma_Size_Of_Product (Near, T);
         Lemma_Times_Monotonic (abs T, Size, abs Near);
         Lemma_Times_Monotonic (abs Near, Distance, Size);
      elsif (D >= 0.0) = (Near >= 0.0) then
         pragma Assert (S = T);
         Lemma_Scaled_Distance (S, D, Near, Distance);
         Lemma_Times_Monotonic (abs S, Size, Distance);
      else
         Lemma_Size_Of_Product (D, S);
         Lemma_Size_Of_Product (Near, T);
         Lemma_Times_Monotonic (abs S, Size, abs D);
         Lemma_Times_Monotonic (abs T, Size, abs Near);
         Lemma_Distributes (abs D, abs Near, Size);
         pragma Assert (abs D + abs Near <= Distance);
         Lemma_Times_Monotonic (abs D + abs Near, Distance, Size);
      end if;
   end Lemma_Two_Slopes;

   procedure Lemma_Bound_Term_Lipschitz
     (D, Near, Distance : Real; Lower, Upper : Bound_Float; Size : Real)
   is
      Over  : constant Real :=
        (if Has_Lower (Lower) then Exact (Lower) else 0.0);
      Under : constant Real :=
        (if Has_Upper (Upper) then Exact (Upper) else 0.0);
   begin
      Lemma_Two_Slopes (D, Near, Distance, Size, Over, Under);
      pragma Assert
        (Bound_Term (D, Lower, Upper) = D * Slope (D, Over, Under));
      pragma Assert
        (Bound_Term (Near, Lower, Upper) = Near * Slope (Near, Over, Under));
   end Lemma_Bound_Term_Lipschitz;

   procedure Lemma_Give_Lipschitz
     (D, Near, Distance : Real; Lower, Upper : Bound_Float; Size : Real)
   is
      Over  : constant Real :=
        (if Has_Lower (Lower) then Size_Of (Lower) else 0.0);
      Under : constant Real :=
        (if Has_Upper (Upper) then 0.0 - Size_Of (Upper) else 0.0);
   begin
      pragma Assert (abs Under = Size_Of (Upper) or else Under = 0.0);
      Lemma_Two_Slopes (D, Near, Distance, Size, Over, Under);
      Lemma_Distributes (0.0, D, Size_Of (Upper));
      Lemma_Distributes (0.0, Size_Of (Upper), D);
      Lemma_Distributes (0.0, Near, Size_Of (Upper));
      Lemma_Distributes (0.0, Size_Of (Upper), Near);
      pragma Assert (Give (D, Lower, Upper) = D * Slope (D, Over, Under));
      pragma Assert
        (Give (Near, Lower, Upper) = Near * Slope (Near, Over, Under));
   end Lemma_Give_Lipschitz;

   --------------------------
   -- Exchange of the sums --
   --------------------------

   --  Over rows 1 .. Rows, the products of columns 1 .. Last of A with Y,
   --  each times the element of X for its column
   function Weighted_Columns
     (A : Matrix; Y, X : Real_Vector; Rows, Last : Natural) return Real
   is
     (if Last = 0 then 0.0
      else Weighted_Columns (A, Y, X, Rows, Last - 1)
             + Column_Product (A, Last, Y, Rows) * X (Last))
   with
     Global => null,
     Pre    => A'First (1) = 1 and then A'First (2) = 1
       and then Y'First = 1 and then X'First = 1
       and then Rows <= A'Last (1) and then Rows <= Y'Last
       and then Last <= A'Last (2) and then Last <= X'Last,
     Subprogram_Variant => (Decreases => Last);

   --  One more row adds that row's product to the sum over the columns.
   procedure Lemma_Add_Row (A : Matrix; Y, X : Real_Vector; Rows : Positive)
   with
     Global => null,
     Pre    => A'First (1) = 1 and then A'First (2) = 1
       and then Y'First = 1 and then X'First = 1
       and then Rows <= A'Last (1) and then Rows <= Y'Last
       and then X'Last <= A'Last (2) and then X'Last in Dimension,
     Post   => Weighted_Columns (A, Y, X, Rows, X'Last)
       = Weighted_Columns (A, Y, X, Rows - 1, X'Last)
           + Y (Rows) * Row_Product (A, Rows, X, X'Last)
   is
   begin
      for Last in 1 .. X'Last loop
         Lemma_Distributes
           (Column_Product (A, Last, Y, Rows - 1),
            Exact (A (Rows, Last)) * Y (Rows), X (Last));
         Lemma_Distributes
           (Row_Product (A, Rows, X, Last - 1),
            Exact (A (Rows, Last)) * X (Last), Y (Rows));
         Lemma_Associates (Exact (A (Rows, Last)), Y (Rows), X (Last));
         pragma Assert
           (Column_Product (A, Last, Y, Rows) * X (Last)
              = Column_Product (A, Last, Y, Rows - 1) * X (Last)
                  + Y (Rows) * (Exact (A (Rows, Last)) * X (Last)));
         pragma Assert
           (Y (Rows) * Row_Product (A, Rows, X, Last)
              = Y (Rows) * Row_Product (A, Rows, X, Last - 1)
                  + Y (Rows) * (Exact (A (Rows, Last)) * X (Last)));
         pragma Assert
           (Weighted_Columns (A, Y, X, Rows, Last)
              = Weighted_Columns (A, Y, X, Rows, Last - 1)
                  + Column_Product (A, Last, Y, Rows) * X (Last));
         pragma Assert
           (Weighted_Columns (A, Y, X, Rows - 1, Last)
              = Weighted_Columns (A, Y, X, Rows - 1, Last - 1)
                  + Column_Product (A, Last, Y, Rows - 1) * X (Last));
         pragma Loop_Invariant
           (Weighted_Columns (A, Y, X, Rows, Last)
              = Weighted_Columns (A, Y, X, Rows - 1, Last)
                  + Y (Rows) * Row_Product (A, Rows, X, Last));
      end loop;
   end Lemma_Add_Row;

   procedure Lemma_No_Rows (A : Matrix; Y, X : Real_Vector)
   with
     Global => null,
     Pre    => A'First (1) = 1 and then A'First (2) = 1
       and then Y'First = 1 and then X'First = 1
       and then A'Last (1) >= 0 and then Y'Last >= 0
       and then X'Last <= A'Last (2) and then X'Last in Dimension,
     Post   => Weighted_Columns (A, Y, X, 0, X'Last) = 0.0
   is
   begin
      for Last in 1 .. X'Last loop
         pragma Loop_Invariant (Weighted_Columns (A, Y, X, 0, Last) = 0.0);
      end loop;
   end Lemma_No_Rows;

   --  Both orders of summation give Y * A * X.
   procedure Lemma_Exchange (A : Matrix; Y, X : Real_Vector)
   with
     Global => null,
     Pre    => A'First (1) = 1 and then A'First (2) = 1
       and then Y'First = 1 and then X'First = 1
       and then Y'Last <= A'Last (1) and then X'Last <= A'Last (2)
       and then Y'Last in Dimension and then X'Last in Dimension,
     Post   => Weighted_Columns (A, Y, X, Y'Last, X'Last)
       = Bilinear (A, Y, X, Y'Last)
   is
   begin
      Lemma_No_Rows (A, Y, X);
      for Rows in 1 .. Y'Last loop
         Lemma_Add_Row (A, Y, X, Rows);
         pragma Loop_Invariant
           (Weighted_Columns (A, Y, X, Rows, X'Last)
              = Bilinear (A, Y, X, Rows));
      end loop;
   end Lemma_Exchange;

   ------------------------
   -- Lemma_Weak_Duality --
   ------------------------

   --  One term: D * V is at least Bound_Term, but for what the bounds give,
   --  and for Tolerance * |V| where one is absent.
   procedure Lemma_Term
     (D, V : Real; Lower, Upper : Bound_Float; Primal, Tolerance : Real)
   with
     Global => null,
     Pre    => Within (V, Lower, Upper, Primal)
       and then Tolerance >= 0.0
       and then Sign_Agrees (D, Lower, Upper, Tolerance),
     Post   => D * V >= Bound_Term (D, Lower, Upper)
       - Primal * Give (D, Lower, Upper)
       - (if Has_Lower (Lower) and then Has_Upper (Upper) then 0.0
          else Tolerance * abs V)
   is
      L : constant Real := Size_Of (Lower);
      U : constant Real := Size_Of (Upper);
   begin
      Lemma_Times_Monotonic (0.0, Tolerance, abs V);
      Lemma_Size_Of_Product (D, V);
      if D >= 0.0 and then Has_Lower (Lower) then
         Lemma_Times_Monotonic (Lower_Limit (Lower, Primal), V, D);
         Lemma_Distributes (Exact (Lower), Primal * L, D);
         Lemma_Associates (Primal, D, L);
         Lemma_Associates (D, Primal, L);
         pragma Assert
           (D * V >= D * Exact (Lower) - Primal * (D * L));
      elsif D < 0.0 and then Has_Upper (Upper) then
         Lemma_Times_Monotonic (V, Upper_Limit (Upper, Primal), 0.0 - D);
         Lemma_Distributes (0.0, D, V);
         Lemma_Distributes (0.0, D, Upper_Limit (Upper, Primal));
         Lemma_Distributes (Exact (Upper), Primal * U, D);
         Lemma_Distributes (0.0, D, U);
         Lemma_Distributes (0.0, D * U, Primal);
         Lemma_Associates (Primal, D, U);
         Lemma_Associates (D, Primal, U);
         pragma Assert
           (D * V >= D * Exact (Upper) - Primal * ((0.0 - D) * U));
      else
         Lemma_Times_Monotonic (abs D, Tolerance, abs V);
         pragma Assert (Give (D, Lower, Upper) = 0.0);
         pragma Assert (Bound_Term (D, Lower, Upper) = 0.0);
      end if;
   end Lemma_Term;

   --  The share of column J in what the bounds of the variables prove
   procedure Lemma_One_Column
     (Model            : Dense_Problem;
      C, S, Y, X       : Real_Vector;
      Primal, Rounding : Real;
      J                : Index)
   with
     Global => null,
     Pre    => Is_Point (Model, C) and then Is_Point (Model, S)
       and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X)
       and then Are_Sizes (S)
       and then Rounding >= 0.0
       and then J <= Model.Num_Vars
       and then Is_Feasible (Model, X, Primal)
       and then Signs_Agree (Model, C, S, Y, Rounding),
     Post   => C (J) * X (J)
       >= Column_Product (Model.A, J, Y, Model.Num_Rows) * X (J)
            + Bound_Term (Reduced_Cost (Model, C, Y, J),
                          Model.Lower (J), Model.Upper (J))
            - Primal * Give (Reduced_Cost (Model, C, Y, J),
                             Model.Lower (J), Model.Upper (J))
            - (Rounding * Loose_Size (Model, S, Y, X, J)
                 - Rounding * Loose_Size (Model, S, Y, X, J - 1))
   is
      D      : constant Real := Reduced_Cost (Model, C, Y, J);
      Terms  : constant Real := Terms_Size (Model, S, Y, J);
      Closed : constant Boolean :=
        Has_Lower (Model.Lower (J)) and then Has_Upper (Model.Upper (J));
      Own    : constant Real :=
        (if Closed then 0.0 else Terms * abs X (J));
   begin
      Lemma_Associates (Rounding, Terms, abs X (J));
      if Closed then
         Lemma_Term
           (D, X (J), Model.Lower (J), Model.Upper (J), Primal, 0.0);
         pragma Assert (Rounding * Own = 0.0);
      else
         Lemma_Times_Monotonic (0.0, Terms, Rounding);
         Lemma_Term
           (D, X (J), Model.Lower (J), Model.Upper (J), Primal,
            Rounding * Terms);
         Lemma_Same_Product (Own, Terms * abs X (J), Rounding);
         pragma Assert (Rounding * Own = (Rounding * Terms) * abs X (J));
      end if;
      pragma Assert
        (D * X (J)
           >= Bound_Term (D, Model.Lower (J), Model.Upper (J))
                - Primal * Give (D, Model.Lower (J), Model.Upper (J))
                - Rounding * Own);
      Lemma_Same_Product
        (Loose_Size (Model, S, Y, X, J),
         Loose_Size (Model, S, Y, X, J - 1) + Own, Rounding);
      Lemma_Distributes (Loose_Size (Model, S, Y, X, J - 1), Own, Rounding);
      pragma Assert
        (Rounding * Loose_Size (Model, S, Y, X, J)
           = Rounding * Loose_Size (Model, S, Y, X, J - 1) + Rounding * Own);
      Lemma_Distributes
        (C (J), Column_Product (Model.A, J, Y, Model.Num_Rows), X (J));
   end Lemma_One_Column;

   procedure Lemma_Weak_Duality
     (Model : Dense_Problem; C, S, Y, X : Real_Vector; Primal, Rounding : Real)
   is
      M : constant Dimension := Model.Num_Rows;
      N : constant Index := Model.Num_Vars;
   begin
      for I in 1 .. M loop
         Lemma_Term
           (Y (I), Row_Product (Model.A, I, X, N),
            Model.Row_Min (I), Model.Row_Max (I), Primal, 0.0);
         Lemma_Distributes
           (Rows_Give (Model, Y, I - 1),
            Give (Y (I), Model.Row_Min (I), Model.Row_Max (I)), Primal);
         pragma Assert
           (Y (I) * Row_Product (Model.A, I, X, X'Last)
              >= Bound_Term (Y (I), Model.Row_Min (I), Model.Row_Max (I))
                   - Primal * Give (Y (I), Model.Row_Min (I),
                                    Model.Row_Max (I)));
         pragma Loop_Invariant
           (Bilinear (Model.A, Y, X, I)
              >= Rows_Bound (Model, Y, I) - Primal * Rows_Give (Model, Y, I));
      end loop;
      pragma Assert
        (Bilinear (Model.A, Y, X, M)
           >= Rows_Bound (Model, Y, M) - Primal * Rows_Give (Model, Y, M));

      for J in 1 .. N loop
         Lemma_One_Column (Model, C, S, Y, X, Primal, Rounding, J);
         Lemma_Distributes
           (Columns_Give (Model, C, Y, J - 1),
            Give (Reduced_Cost (Model, C, Y, J),
                  Model.Lower (J), Model.Upper (J)),
            Primal);
         pragma Assert (Dot (C, X, J) = Dot (C, X, J - 1) + C (J) * X (J));
         pragma Assert
           (Weighted_Columns (Model.A, Y, X, M, J)
              = Weighted_Columns (Model.A, Y, X, M, J - 1)
                  + Column_Product (Model.A, J, Y, M) * X (J));
         pragma Assert
           (Primal * Columns_Give (Model, C, Y, J)
              = Primal * Columns_Give (Model, C, Y, J - 1)
                  + Primal * Give (Reduced_Cost (Model, C, Y, J),
                                   Model.Lower (J), Model.Upper (J)));
         pragma Loop_Invariant
           (Dot (C, X, J)
              >= Weighted_Columns (Model.A, Y, X, M, J)
                   + Columns_Bound (Model, C, Y, J)
                   - Primal * Columns_Give (Model, C, Y, J)
                   - Rounding * Loose_Size (Model, S, Y, X, J));
      end loop;
      Lemma_Exchange (Model.A, Y, X);
      Lemma_Distributes
        (Rows_Give (Model, Y, M), Columns_Give (Model, C, Y, N), Primal);
   end Lemma_Weak_Duality;

   procedure Lemma_Nothing_Loose (Model : Dense_Problem; S, Y, X : Real_Vector)
   is
   begin
      if Has_All_Bounds (Model) then
         for J in 1 .. Model.Num_Vars loop
            pragma Loop_Invariant (Loose_Size (Model, S, Y, X, J) = 0.0);
         end loop;
      end if;
   end Lemma_Nothing_Loose;

   ---------------------
   -- Theorem_Optimal --
   ---------------------

   procedure Theorem_Optimal
     (Model     : Dense_Problem;
      Answer    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
   begin
      Lemma_Weak_Duality
        (Model, Min_Cost (Model), Sizes (Min_Cost (Model)),
         Oriented (Model.Sense, Answer.Row_Dual), Other,
         0.0, Exact (Tolerance.Rounding));
      Lemma_Nothing_Loose
        (Model, Sizes (Min_Cost (Model)),
         Oriented (Model.Sense, Answer.Row_Dual), Other);
   end Theorem_Optimal;

   ------------------------
   -- Theorem_Infeasible --
   ------------------------

   procedure Theorem_Infeasible
     (Model     : Dense_Problem;
      Farkas    : Vector;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
      C : constant Real_Vector := No_Cost (Model);
      Y : constant Real_Vector := Oriented (Minimize, Farkas);
   begin
      for J in 1 .. Model.Num_Vars loop
         pragma Loop_Invariant (Dot (C, Other, J) = 0.0);
      end loop;
      if Is_Feasible (Model, Other, Exact (Tolerance.Primal)) then
         Lemma_Weak_Duality
           (Model, C, C, Y, Other, Exact (Tolerance.Primal),
            Exact (Tolerance.Rounding));
      end if;
      if Is_Feasible (Model, Other, 0.0) then
         Lemma_Weak_Duality
           (Model, C, C, Y, Other, 0.0, Exact (Tolerance.Rounding));
      end if;
      Lemma_Nothing_Loose (Model, C, Y, Other);
      pragma Assert
        (if Has_All_Bounds (Model)
         then Exact (Tolerance.Rounding)
                * Loose_Size (Model, C, Y, Other, Model.Num_Vars) = 0.0);
   end Theorem_Infeasible;

   --------------------------
   -- Theorem_Out_Of_Reach --
   --------------------------

   --  The row, or with Maximize its opposite, is at least what the bounds of
   --  the variables allow.
   procedure Lemma_Reach
     (Model : Dense_Problem;
      Sense : Objective_Sense;
      I     : Index;
      X     : Real_Vector)
   with
     Global => null,
     Pre    => I <= Model.Num_Rows
       and then Is_Point (Model, X)
       and then
       (for all J in 1 .. Model.Num_Vars =>
          Within (X (J), Model.Lower (J), Model.Upper (J), 0.0)
          and then
          Sign_Agrees (Oriented (Sense, Model.A (I, J)),
                       Model.Lower (J), Model.Upper (J), 0.0)),
     Post   =>
       (if Sense = Minimize
        then Row_Product (Model.A, I, X, Model.Num_Vars)
        else 0.0 - Row_Product (Model.A, I, X, Model.Num_Vars))
         >= Row_Reach (Model, Sense, I, Model.Num_Vars)
   is
      A : Real;
   begin
      for J in 1 .. Model.Num_Vars loop
         A := Exact (Model.A (I, J));
         Lemma_Term
           (Oriented (Sense, Model.A (I, J)), X (J),
            Model.Lower (J), Model.Upper (J), 0.0, 0.0);
         Lemma_Distributes (0.0, A, X (J));
         pragma Assert
           (Oriented (Sense, Model.A (I, J)) * X (J)
              >= Bound_Term (Oriented (Sense, Model.A (I, J)),
                             Model.Lower (J), Model.Upper (J)));
         pragma Loop_Invariant
           ((if Sense = Minimize then Row_Product (Model.A, I, X, J)
             else 0.0 - Row_Product (Model.A, I, X, J))
              >= Row_Reach (Model, Sense, I, J));
      end loop;
   end Lemma_Reach;

   procedure Theorem_Out_Of_Reach
     (Model : Dense_Problem; I : Index; X : Real_Vector)
   is
   begin
      if Is_Feasible (Model, X, 0.0) then
         for Sense in Objective_Sense loop
            if (for all J in 1 .. Model.Num_Vars =>
                  Sign_Agrees (Oriented (Sense, Model.A (I, J)),
                               Model.Lower (J), Model.Upper (J), 0.0))
            then
               Lemma_Reach (Model, Sense, I, X);
            end if;
            pragma Loop_Invariant
              (for all S in Objective_Sense'First .. Sense =>
                 (if (for all J in 1 .. Model.Num_Vars =>
                        Sign_Agrees (Oriented (S, Model.A (I, J)),
                                     Model.Lower (J), Model.Upper (J), 0.0))
                  then
                    (if S = Minimize
                     then Row_Product (Model.A, I, X, Model.Num_Vars)
                     else 0.0 - Row_Product (Model.A, I, X, Model.Num_Vars))
                      >= Row_Reach (Model, S, I, Model.Num_Vars)));
         end loop;
         pragma Assert
           (Within (Row_Product (Model.A, I, X, Model.Num_Vars),
                    Model.Row_Min (I), Model.Row_Max (I), 0.0));
      end if;
   end Theorem_Out_Of_Reach;

   -----------------------

   procedure Lemma_Dot_Along (C, X, Ray : Real_Vector; Step : Real)
   with
     Global => null,
     Pre    => C'First = 1 and then X'First = 1 and then Ray'First = 1
       and then C'Last = X'Last and then X'Last = Ray'Last
       and then X'Last in Dimension,
     Post   => Dot (C, Along (X, Ray, Step), X'Last)
       = Dot (C, X, X'Last) + Step * Dot (C, Ray, X'Last)
   is
   begin
      for J in X'Range loop
         Lemma_Distributes (X (J), Step * Ray (J), C (J));
         Lemma_Associates (Step, C (J), Ray (J));
         Lemma_Associates (C (J), Step, Ray (J));
         Lemma_Distributes (Dot (C, Ray, J - 1), C (J) * Ray (J), Step);
         pragma Assert
           (C (J) * Along (X, Ray, Step) (J)
              = C (J) * X (J) + Step * (C (J) * Ray (J)));
         pragma Assert
           (Step * Dot (C, Ray, J)
              = Step * Dot (C, Ray, J - 1) + Step * (C (J) * Ray (J)));
         pragma Loop_Invariant
           (Dot (C, Along (X, Ray, Step), J)
              = Dot (C, X, J) + Step * Dot (C, Ray, J));
      end loop;
   end Lemma_Dot_Along;

   procedure Lemma_Row_Along
     (A : Matrix; I : Positive; X, Ray : Real_Vector; Step : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then Ray'First = 1 and then X'Last = Ray'Last
       and then A'First (2) = 1 and then X'Last <= A'Last (2)
       and then X'Last in Dimension
       and then I in A'Range (1),
     Post   => Row_Product (A, I, Along (X, Ray, Step), X'Last)
       = Row_Product (A, I, X, X'Last)
           + Step * Row_Product (A, I, Ray, X'Last)
   is
   begin
      for J in X'Range loop
         Lemma_Distributes (X (J), Step * Ray (J), Exact (A (I, J)));
         Lemma_Associates (Step, Exact (A (I, J)), Ray (J));
         Lemma_Associates (Exact (A (I, J)), Step, Ray (J));
         Lemma_Distributes
           (Row_Product (A, I, Ray, J - 1), Exact (A (I, J)) * Ray (J),
            Step);
         pragma Assert
           (Exact (A (I, J)) * Along (X, Ray, Step) (J)
              = Exact (A (I, J)) * X (J)
                  + Step * (Exact (A (I, J)) * Ray (J)));
         pragma Assert
           (Step * Row_Product (A, I, Ray, J)
              = Step * Row_Product (A, I, Ray, J - 1)
                  + Step * (Exact (A (I, J)) * Ray (J)));
         pragma Assert
           (Row_Product (A, I, Along (X, Ray, Step), J)
              = Row_Product (A, I, Along (X, Ray, Step), J - 1)
                  + Exact (A (I, J)) * Along (X, Ray, Step) (J));
         pragma Loop_Invariant
           (Row_Product (A, I, Along (X, Ray, Step), J)
              = Row_Product (A, I, X, J)
                  + Step * Row_Product (A, I, Ray, J));
      end loop;
   end Lemma_Row_Along;

   --  A step that changes a value by Step * Change
   procedure Lemma_Stays_Near
     (Value, Change, Drift, Step : Real;
      Lower, Upper               : Bound_Float;
      Tolerance                  : Real)
   with
     Global => null,
     Pre    => Within (Value, Lower, Upper, Tolerance)
       and then Step >= 0.0
       and then Is_Still (Change, Lower, Upper, Drift),
     Post   => Is_Near
       (Value + Step * Change, Lower, Upper, Tolerance, Step * Drift)
   is
   begin
      Lemma_Distributes (0.0, Drift, Step);
      if Has_Lower (Lower) then
         Lemma_Times_Monotonic (0.0 - Drift, Change, Step);
      end if;
      if Has_Upper (Upper) then
         Lemma_Times_Monotonic (Change, Drift, Step);
      end if;
   end Lemma_Stays_Near;

   --  The same for the value of row I, by a step along Ray
   procedure Lemma_Row_Stays_Near
     (Model               : Dense_Problem;
      X, Ray              : Real_Vector;
      I                   : Index;
      Primal, Drift, Step : Real)
   with
     Global => null,
     Pre    => Is_Point (Model, X) and then Is_Point (Model, Ray)
       and then I <= Model.Num_Rows
       and then Step >= 0.0
       and then
       Within
         (Row_Product (Model.A, I, X, Model.Num_Vars),
          Model.Row_Min (I), Model.Row_Max (I), Primal)
       and then
       Is_Still
         (Row_Product (Model.A, I, Ray, Model.Num_Vars),
          Model.Row_Min (I), Model.Row_Max (I),
          Drift * Row_Size (Model.A, I, Ray, Model.Num_Vars)),
     Post   =>
       Is_Near
         (Row_Product (Model.A, I, Along (X, Ray, Step), Model.Num_Vars),
          Model.Row_Min (I), Model.Row_Max (I), Primal,
          (Step * Drift) * Row_Size (Model.A, I, Ray, Model.Num_Vars))
   is
      Value  : constant Real := Row_Product (Model.A, I, X, X'Last);
      Change : constant Real := Row_Product (Model.A, I, Ray, X'Last);
      Size   : constant Real := Row_Size (Model.A, I, Ray, X'Last);
   begin
      Lemma_Row_Along (Model.A, I, X, Ray, Step);
      Lemma_Stays_Near
        (Value, Change, Drift * Size, Step, Model.Row_Min (I),
         Model.Row_Max (I), Primal);
      Lemma_Associates (Step, Drift, Size);
      pragma Assert
        (Row_Product (Model.A, I, Along (X, Ray, Step), X'Last)
           = Value + Step * Change);
      pragma Assert (Step * (Drift * Size) = (Step * Drift) * Size);
   end Lemma_Row_Stays_Near;

   --  A step along a ray that Stays_Inside
   procedure Lemma_Step_Inside
     (Model               : Dense_Problem;
      X, Ray              : Vector;
      Primal, Drift, Step : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Ray'First = 1 and then Ray'Last = Model.Num_Vars
       and then Is_Feasible (Model, Exact (X), Primal)
       and then Stays_Inside (Model, Ray, Drift)
       and then Step >= 0.0,
     Post   => Is_Near_Feasible
       (Model, Along (Exact (X), Exact (Ray), Step), Exact (Ray), Primal,
        Step * Drift)
   is
      From : constant Real_Vector := Exact (X);
      Dir  : constant Real_Vector := Exact (Ray);
   begin
      for J in 1 .. Model.Num_Vars loop
         if Ray (J) >= 0.0 then
            Lemma_Times_Monotonic (0.0, Dir (J), Step);
         end if;
         if Ray (J) <= 0.0 then
            Lemma_Times_Monotonic (Dir (J), 0.0, Step);
         end if;
         pragma Loop_Invariant
           (for all K in 1 .. J =>
              Within (Along (From, Dir, Step) (K),
                      Model.Lower (K), Model.Upper (K), Primal));
      end loop;
      for I in 1 .. Model.Num_Rows loop
         Lemma_Row_Stays_Near (Model, From, Dir, I, Primal, Drift, Step);
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              Is_Near
                (Row_Product
                   (Model.A, K, Along (From, Dir, Step), Model.Num_Vars),
                 Model.Row_Min (K), Model.Row_Max (K), Primal,
                 (Step * Drift)
                    * Row_Size (Model.A, K, Dir, Model.Num_Vars)));
      end loop;
   end Lemma_Step_Inside;

   procedure Lemma_Nonnegative (X : Finite_Float)
   with
     Global => null,
     Pre    => X >= 0.0,
     Post   => Exact (X) >= 0.0
   is
   begin
      null;
   end Lemma_Nonnegative;

   --  The descent along a ray exceeds this, so it is positive.
   procedure Lemma_Size_Of_Terms
     (S, T : Real_Vector; Tolerance : Tolerance_Value)
   with
     Global => null,
     Pre    => S'First = 1 and then T'First = 1 and then S'Last = T'Last
       and then S'Last in Dimension
       and then Are_Sizes (S) and then Are_Sizes (T),
     Post   => Exact (Tolerance) * Dot (S, T, S'Last) >= 0.0
   is
   begin
      for J in S'Range loop
         Lemma_Times_Monotonic (0.0, S (J), T (J));
         pragma Loop_Invariant (Dot (S, T, J) >= 0.0);
      end loop;
      Lemma_Nonnegative (Tolerance);
      Lemma_Times_Monotonic (0.0, Dot (S, T, S'Last), Exact (Tolerance));
   end Lemma_Size_Of_Terms;

   procedure Theorem_Unbounded
     (Model     : Dense_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real)
   is
   begin
      Lemma_Dot_Along (Min_Cost (Model), Exact (X), Exact (Ray), Step);
      Lemma_Distributes
        (0.0, Dot (Min_Cost (Model), Exact (Ray), Model.Num_Vars), Step);
      Lemma_Size_Of_Terms
        (Sizes (Min_Cost (Model)), Sizes (Exact (Ray)), Tolerance.Rounding);
      pragma Assert (Stays_Inside (Model, Ray, Exact (Tolerance.Rounding)));
      Lemma_Step_Inside
        (Model, X, Ray, Exact (Tolerance.Primal), Exact (Tolerance.Rounding),
         Step);
   end Theorem_Unbounded;

   ------------------------
   -- Theorem_QP_Optimal --
   ------------------------

   procedure Lemma_Row_Difference
     (Q : Matrix; I : Positive; U, V : Real_Vector)
   with
     Global => null,
     Pre    => U'First = 1 and then V'First = 1 and then U'Last = V'Last
       and then Q'First (2) = 1 and then U'Last <= Q'Last (2)
       and then U'Last in Dimension
       and then I in Q'Range (1),
     Post   => Row_Product (Q, I, Difference (U, V), U'Last)
       = Row_Product (Q, I, U, U'Last) - Row_Product (Q, I, V, U'Last)
   is
   begin
      for J in U'Range loop
         Lemma_Distributes (U (J), V (J), Exact (Q (I, J)));
         pragma Loop_Invariant
           (Row_Product (Q, I, Difference (U, V), J)
              = Row_Product (Q, I, U, J) - Row_Product (Q, I, V, J));
      end loop;
   end Lemma_Row_Difference;

   procedure Lemma_Bilinear_Differences
     (Q : Matrix; U, V, W : Real_Vector)
   with
     Global => null,
     Pre    => Q'First (1) = 1 and then Q'First (2) = 1
       and then Q'Last (1) = U'Last and then Q'Last (2) = U'Last
       and then U'First = 1 and then V'First = 1 and then W'First = 1
       and then V'Last = U'Last and then W'Last = U'Last
       and then U'Last in Dimension,
     Post   =>
       Bilinear (Q, Difference (U, V), W, U'Last)
         = Bilinear (Q, U, W, U'Last) - Bilinear (Q, V, W, U'Last)
       and then
       Bilinear (Q, W, Difference (U, V), U'Last)
         = Bilinear (Q, W, U, U'Last) - Bilinear (Q, W, V, U'Last)
   is
   begin
      for I in U'Range loop
         Lemma_Distributes (U (I), V (I), Row_Product (Q, I, W, W'Last));
         pragma Assert
           (Difference (U, V) (I) * Row_Product (Q, I, W, W'Last)
              = U (I) * Row_Product (Q, I, W, W'Last)
                  - V (I) * Row_Product (Q, I, W, W'Last));
         pragma Loop_Invariant
           (Bilinear (Q, Difference (U, V), W, I)
              = Bilinear (Q, U, W, I) - Bilinear (Q, V, W, I));
      end loop;
      for I in U'Range loop
         Lemma_Row_Difference (Q, I, U, V);
         Lemma_Distributes
           (Row_Product (Q, I, U, U'Last), Row_Product (Q, I, V, V'Last),
            W (I));
         pragma Assert
           (W (I) * Row_Product (Q, I, Difference (U, V),
                                 Difference (U, V)'Last)
              = W (I) * Row_Product (Q, I, U, U'Last)
                  - W (I) * Row_Product (Q, I, V, V'Last));
         pragma Loop_Invariant
           (Bilinear (Q, W, Difference (U, V), I)
              = Bilinear (Q, W, U, I) - Bilinear (Q, W, V, I));
      end loop;
   end Lemma_Bilinear_Differences;

   procedure Lemma_Bilinear_Symmetric (Q : Matrix; U, V : Real_Vector)
   with
     Global => null,
     Pre    => Q'First (1) = 1 and then Q'First (2) = 1
       and then Q'Last (1) = U'Last and then Q'Last (2) = U'Last
       and then U'First = 1 and then V'First = 1 and then V'Last = U'Last
       and then U'Last in Dimension
       and then Is_Symmetric (Q),
     Post   => Bilinear (Q, U, V, U'Last) = Bilinear (Q, V, U, U'Last)
   is
   begin
      Lemma_Exchange (Q, U, V);
      for J in U'Range loop
         for I in U'Range loop
            pragma Assert (Q (I, J) = Q (J, I));
            pragma Assert
              (Exact (Q (I, J)) * U (I) = Exact (Q (J, I)) * U (I));
            pragma Loop_Invariant
              (Column_Product (Q, J, U, I) = Row_Product (Q, J, U, I));
         end loop;
         pragma Assert
           (Column_Product (Q, J, U, U'Last) * V (J)
              = V (J) * Row_Product (Q, J, U, U'Last));
         pragma Loop_Invariant
           (Weighted_Columns (Q, U, V, U'Last, J) = Bilinear (Q, V, U, J));
      end loop;
   end Lemma_Bilinear_Symmetric;

   procedure Theorem_QP_Optimal
     (Model     : Quadratic_Problem;
      Answer    : Solution;
      Tolerance : Tolerances;
      Other     : Real_Vector)
   is
      N : constant Index := Model.Num_Vars;
      X : constant Real_Vector := Exact (Answer.X);
      G : constant Real_Vector := Gradient (Model, X);
      C : constant Real_Vector := Oriented (Minimize, Model.Linear.Cost);
   begin
      --  The objective is above its tangent at X.
      Lemma_Bilinear_Differences (Model.Q, Other, X, Difference (Other, X));
      Lemma_Bilinear_Differences (Model.Q, Other, X, Other);
      Lemma_Bilinear_Differences (Model.Q, Other, X, X);
      Lemma_Bilinear_Symmetric (Model.Q, Other, X);
      pragma Assert
        (Curvature (Model, Difference (Other, X))
           = Curvature (Model, Other)
               - 2.0 * Bilinear (Model.Q, Other, X, N)
               + Curvature (Model, X));
      for J in 1 .. N loop
         Lemma_Distributes
           (C (J), Row_Product (Model.Q, J, X, N), Other (J));
         pragma Assert
           (G (J) * Other (J)
              = C (J) * Other (J)
                  + Other (J) * Row_Product (Model.Q, J, X, X'Last));
         pragma Loop_Invariant
           (Dot (G, Other, J)
              = Dot (C, Other, J) + Bilinear (Model.Q, Other, X, J));
      end loop;
      pragma Assert
        (Objective_Value (Model, Other)
           >= Dot (G, Other, N) - 0.5 * Curvature (Model, X));

      --  The multipliers bound the tangent.
      Lemma_Nonnegative (Tolerance.Rounding);
      Lemma_Weak_Duality
        (Model.Linear, G, Gradient_Size (Model, X),
         Oriented (Minimize, Answer.Row_Dual), Other, 0.0,
         Exact (Tolerance.Rounding));
      Lemma_Nothing_Loose
        (Model.Linear, Gradient_Size (Model, X),
         Oriented (Minimize, Answer.Row_Dual), Other);
   end Theorem_QP_Optimal;

   --------------------------
   -- Theorem_QP_Unbounded --
   --------------------------

   procedure Lemma_Bilinear_Along
     (Q : Matrix; X, Ray, W : Real_Vector; Step : Real)
   with
     Global => null,
     Pre    => Q'First (1) = 1 and then Q'First (2) = 1
       and then Q'Last (1) = X'Last and then Q'Last (2) = X'Last
       and then X'First = 1 and then Ray'First = 1 and then W'First = 1
       and then Ray'Last = X'Last and then W'Last = X'Last
       and then X'Last in Dimension,
     Post   =>
       Bilinear (Q, Along (X, Ray, Step), W, X'Last)
         = Bilinear (Q, X, W, X'Last) + Step * Bilinear (Q, Ray, W, X'Last)
       and then
       Bilinear (Q, W, Along (X, Ray, Step), X'Last)
         = Bilinear (Q, W, X, X'Last) + Step * Bilinear (Q, W, Ray, X'Last)
   is
      P    : constant Real_Vector := Along (X, Ray, Step);
      R, S : Real;
   begin
      for I in X'Range loop
         R := Row_Product (Q, I, W, W'Last);
         Lemma_Distributes (X (I), Step * Ray (I), R);
         Lemma_Associates (Step, Ray (I), R);
         Lemma_Distributes (Bilinear (Q, Ray, W, I - 1), Ray (I) * R, Step);
         pragma Assert (P (I) * R = X (I) * R + Step * (Ray (I) * R));
         pragma Assert
           (Step * Bilinear (Q, Ray, W, I)
              = Step * Bilinear (Q, Ray, W, I - 1) + Step * (Ray (I) * R));
         pragma Loop_Invariant
           (Bilinear (Q, P, W, I)
              = Bilinear (Q, X, W, I) + Step * Bilinear (Q, Ray, W, I));
      end loop;
      for I in X'Range loop
         R := Row_Product (Q, I, X, X'Last);
         S := Row_Product (Q, I, Ray, Ray'Last);
         Lemma_Row_Along (Q, I, X, Ray, Step);
         pragma Assert (Row_Product (Q, I, P, P'Last) = R + Step * S);
         Lemma_Distributes (R, Step * S, W (I));
         Lemma_Associates (Step, W (I), S);
         Lemma_Associates (W (I), Step, S);
         Lemma_Distributes (Bilinear (Q, W, Ray, I - 1), W (I) * S, Step);
         pragma Assert
           (W (I) * Row_Product (Q, I, P, P'Last)
              = W (I) * R + Step * (W (I) * S));
         pragma Assert
           (Bilinear (Q, W, Ray, I)
              = Bilinear (Q, W, Ray, I - 1) + W (I) * S);
         pragma Assert
           (Step * Bilinear (Q, W, Ray, I)
              = Step * Bilinear (Q, W, Ray, I - 1) + Step * (W (I) * S));
         pragma Loop_Invariant
           (Bilinear (Q, W, P, I)
              = Bilinear (Q, W, X, I) + Step * Bilinear (Q, W, Ray, I));
      end loop;
   end Lemma_Bilinear_Along;

   --  The slope of the objective at X along Dir
   procedure Lemma_Slope
     (Model : Quadratic_Problem; X, Dir : Real_Vector)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Dir'First = 1 and then Dir'Last = Model.Num_Vars,
     Post   => Dot (Gradient (Model, X), Dir, Model.Num_Vars)
       = Dot (Oriented (Minimize, Model.Linear.Cost), Dir, Model.Num_Vars)
           + Bilinear (Model.Q, Dir, X, Model.Num_Vars)
   is
      G : constant Real_Vector := Gradient (Model, X);
      C : constant Real_Vector := Oriented (Minimize, Model.Linear.Cost);
   begin
      for J in 1 .. Model.Num_Vars loop
         Lemma_Distributes
           (C (J), Row_Product (Model.Q, J, X, X'Last), Dir (J));
         pragma Assert
           (G (J) * Dir (J)
              = C (J) * Dir (J)
                  + Dir (J) * Row_Product (Model.Q, J, X, X'Last));
         pragma Loop_Invariant
           (Dot (G, Dir, J)
              = Dot (C, Dir, J) + Bilinear (Model.Q, Dir, X, J));
      end loop;
   end Lemma_Slope;

   --  The objective along a line is a parabola.
   procedure Lemma_Objective_Along
     (Model : Quadratic_Problem; X, Dir : Real_Vector; Step : Real)
   with
     Global => null,
     Pre    => X'First = 1 and then X'Last = Model.Num_Vars
       and then Dir'First = 1 and then Dir'Last = Model.Num_Vars
       and then Is_Symmetric (Model.Q),
     Post   => Objective_Value (Model, Along (X, Dir, Step))
       = Objective_Value (Model, X)
           + Step * Dot (Gradient (Model, X), Dir, Model.Num_Vars)
           + 0.5 * (Step * (Step * Curvature (Model, Dir)))
   is
      N    : constant Index := Model.Num_Vars;
      P    : constant Real_Vector := Along (X, Dir, Step);
      C    : constant Real_Vector := Oriented (Minimize, Model.Linear.Cost);
      Turn : constant Real := Bilinear (Model.Q, Dir, X, N);
      Bend : constant Real := Step * Bilinear (Model.Q, Dir, Dir, N);
      Rise : constant Real := Dot (C, Dir, N);
      Both : constant Real := Dot (Gradient (Model, X), Dir, N);
   begin
      Lemma_Bilinear_Along (Model.Q, X, Dir, P, Step);
      Lemma_Bilinear_Along (Model.Q, X, Dir, X, Step);
      Lemma_Bilinear_Along (Model.Q, X, Dir, Dir, Step);
      Lemma_Bilinear_Symmetric (Model.Q, X, Dir);
      pragma Assert
        (Bilinear (Model.Q, X, P, N) = Curvature (Model, X) + Step * Turn);
      pragma Assert (Bilinear (Model.Q, Dir, P, N) = Turn + Bend);
      Lemma_Same_Product
        (Bilinear (Model.Q, Dir, P, N), Turn + Bend, Step);
      Lemma_Distributes (Turn, Bend, Step);
      pragma Assert
        (Curvature (Model, P)
           = Curvature (Model, X) + 2.0 * (Step * Turn) + Step * Bend);
      Lemma_Dot_Along (C, X, Dir, Step);
      pragma Assert (Dot (C, P, N) = Dot (C, X, N) + Step * Rise);
      Lemma_Slope (Model, X, Dir);
      pragma Assert (Both = Rise + Turn);
      Lemma_Distributes (Rise, Turn, Step);
      pragma Assert (Step * Both = Step * Rise + Step * Turn);
      pragma Assert
        (Objective_Value (Model, P)
           = 0.5 * Curvature (Model, P) + Dot (C, P, N));
      pragma Assert
        (Objective_Value (Model, X)
           = 0.5 * Curvature (Model, X) + Dot (C, X, N));
   end Lemma_Objective_Along;

   procedure Theorem_QP_Unbounded
     (Model     : Quadratic_Problem;
      X, Ray    : Vector;
      Tolerance : Tolerances;
      Step      : Real)
   is
      Rate : constant Real := Descent (Model, X, Ray);
      Bend : constant Real := Curvature (Model, Exact (Ray));
      Most : constant Real :=
        Exact (Tolerance.Rounding)
          * Bilinear_Size (Model.Q, Exact (Ray), Exact (Ray), Model.Num_Vars);
   begin
      Lemma_Objective_Along (Model, Exact (X), Exact (Ray), Step);
      Lemma_Distributes
        (0.0,
         Dot (Gradient (Model, Exact (X)), Exact (Ray), Model.Num_Vars),
         Step);
      pragma Assert
        (Step * Dot (Gradient (Model, Exact (X)), Exact (Ray),
                     Model.Num_Vars)
           = 0.0 - Step * Rate);
      Lemma_Times_Monotonic (Bend, Most, Step);
      Lemma_Times_Monotonic (Step * Bend, Step * Most, Step);
      pragma Assert (Step * (Step * Bend) <= Step * (Step * Most));
      Lemma_Size_Of_Terms
        (Gradient_Size (Model, Exact (X)), Sizes (Exact (Ray)),
         Tolerance.Rounding);
      Lemma_Step_Inside
        (Model.Linear, X, Ray, Exact (Tolerance.Primal),
         Exact (Tolerance.Rounding), Step);
   end Theorem_QP_Unbounded;

end Optimization.Spec.Lemmas;
