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

   --------------------------------
   -- Lemma_Bound_Term_Lipschitz --
   --------------------------------

   procedure Lemma_Bound_Term_Lipschitz
     (D, Near, Distance : Real; Lower, Upper : Bound_Float; Size : Real)
   is
      --  The factor of D (or of Near) in its term: a bound or zero
      function Slope (At_Lower : Boolean) return Real is
        (if At_Lower
         then (if Has_Lower (Lower) then Exact (Lower) else 0.0)
         else (if Has_Upper (Upper) then Exact (Upper) else 0.0));

      S : constant Real := Slope (D >= 0.0);
      T : constant Real := Slope (Near >= 0.0);
   begin
      pragma Assert (abs S <= Size and then abs T <= Size);
      pragma Assert (Bound_Term (D, Lower, Upper) = D * S);
      pragma Assert (Bound_Term (Near, Lower, Upper) = Near * T);
      if (D >= 0.0) = (Near >= 0.0) then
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
   end Lemma_Bound_Term_Lipschitz;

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

   --  One term: D * V is at least Bound_Term, but for Slack * |V| where a
   --  bound is absent.
   procedure Lemma_Term
     (D, V : Real; Lower, Upper : Bound_Float; Slack : Real)
   with
     Global => null,
     Pre    => Within (V, Lower, Upper, 0.0)
       and then Slack >= 0.0
       and then (if not Has_Lower (Lower) then D <= Slack)
       and then (if not Has_Upper (Upper) then D >= 0.0 - Slack),
     Post   => D * V >= Bound_Term (D, Lower, Upper)
       - (if Has_Lower (Lower) and then Has_Upper (Upper) then 0.0
          else Slack * abs V)
   is
   begin
      Lemma_Times_Monotonic (0.0, Slack, abs V);
      Lemma_Size_Of_Product (D, V);
      Lemma_Times_Monotonic (abs D, abs D, abs V);
      if D >= 0.0 then
         if Has_Lower (Lower) then
            Lemma_Times_Monotonic (Exact (Lower), V, D);
         else
            Lemma_Times_Monotonic (abs D, Slack, abs V);
         end if;
      else
         if Has_Upper (Upper) then
            Lemma_Times_Monotonic (V, Exact (Upper), 0.0 - D);
            Lemma_Distributes (0.0, D, V);
            Lemma_Distributes (0.0, D, Exact (Upper));
         else
            Lemma_Times_Monotonic (abs D, Slack, abs V);
         end if;
      end if;
   end Lemma_Term;

   --  The share of column J in what the bounds of the variables prove
   procedure Lemma_One_Column
     (Model : Dense_Problem; C, Y, X : Real_Vector; Slack : Real; J : Index)
   with
     Global => null,
     Pre    => Is_Point (Model, C)
       and then Are_Multipliers (Model, Y)
       and then Is_Point (Model, X)
       and then Slack >= 0.0
       and then J <= Model.Num_Vars
       and then Is_Feasible (Model, X, 0.0)
       and then Signs_Agree (Model, C, Y, Slack),
     Post   => C (J) * X (J)
       >= Column_Product (Model.A, J, Y, Model.Num_Rows) * X (J)
            + Bound_Term (Reduced_Cost (Model, C, Y, J),
                          Model.Lower (J), Model.Upper (J))
            - (Slack * Unbounded_Size (Model, C, X, J)
                 - Slack * Unbounded_Size (Model, C, X, J - 1))
   is
      D     : constant Real := Reduced_Cost (Model, C, Y, J);
      Scale : constant Real := Scale_Of (C (J));
      Own   : constant Real :=
        (if Has_Lower (Model.Lower (J)) and then Has_Upper (Model.Upper (J))
         then 0.0 else Scale * abs X (J));
   begin
      Lemma_Times_Monotonic (0.0, Slack, Scale);
      Lemma_Term
        (D, X (J), Model.Lower (J), Model.Upper (J), Slack * Scale);
      if Has_Lower (Model.Lower (J)) and then Has_Upper (Model.Upper (J)) then
         pragma Assert (Slack * Own = 0.0);
      else
         Lemma_Same_Product (Own, Scale * abs X (J), Slack);
         Lemma_Associates (Slack, Scale, abs X (J));
         pragma Assert (Slack * Own = (Slack * Scale) * abs X (J));
      end if;
      pragma Assert
        (D * X (J)
           >= Bound_Term (D, Model.Lower (J), Model.Upper (J)) - Slack * Own);
      Lemma_Same_Product
        (Unbounded_Size (Model, C, X, J),
         Unbounded_Size (Model, C, X, J - 1) + Own, Slack);
      Lemma_Distributes (Unbounded_Size (Model, C, X, J - 1), Own, Slack);
      pragma Assert
        (Slack * Unbounded_Size (Model, C, X, J)
           = Slack * Unbounded_Size (Model, C, X, J - 1) + Slack * Own);
      Lemma_Distributes
        (C (J), Column_Product (Model.A, J, Y, Model.Num_Rows), X (J));
   end Lemma_One_Column;

   procedure Lemma_Weak_Duality
     (Model : Dense_Problem; C, Y, X : Real_Vector; Slack : Real)
   is
      M : constant Dimension := Model.Num_Rows;
      N : constant Index := Model.Num_Vars;
   begin
      for I in 1 .. M loop
         Lemma_Term
           (Y (I), Row_Product (Model.A, I, X, N),
            Model.Row_Min (I), Model.Row_Max (I), 0.0);
         pragma Assert
           (Y (I) * Row_Product (Model.A, I, X, X'Last)
              >= Bound_Term (Y (I), Model.Row_Min (I), Model.Row_Max (I)));
         pragma Loop_Invariant
           (Bilinear (Model.A, Y, X, I) >= Rows_Bound (Model, Y, I));
      end loop;
      pragma Assert
        (Bilinear (Model.A, Y, X, M) >= Rows_Bound (Model, Y, M));

      for J in 1 .. N loop
         Lemma_One_Column (Model, C, Y, X, Slack, J);
         pragma Loop_Invariant
           (Dot (C, X, J)
              >= Weighted_Columns (Model.A, Y, X, M, J)
                   + Columns_Bound (Model, C, Y, J)
                   - Slack * Unbounded_Size (Model, C, X, J));
      end loop;
      Lemma_Exchange (Model.A, Y, X);
   end Lemma_Weak_Duality;

   ---------------------
   -- Theorem_Optimal --
   ---------------------

   procedure Theorem_Optimal
     (Model  : Dense_Problem;
      Answer : Solution;
      Slack  : Tolerances;
      Other  : Real_Vector)
   is
   begin
      Lemma_Weak_Duality
        (Model, Min_Cost (Model), Oriented (Model.Sense, Answer.Row_Dual),
         Other, Exact (Slack.Dual));
   end Theorem_Optimal;

   ------------------------
   -- Theorem_Infeasible --
   ------------------------

   procedure Theorem_Infeasible
     (Model  : Dense_Problem;
      Farkas : Vector;
      Slack  : Tolerance;
      Other  : Real_Vector)
   is
      Bound : constant Real := Contradiction (Model, Farkas);
      Total : constant Real :=
        Unbounded_Size (Model, No_Cost (Model), Other, Model.Num_Vars);
   begin
      if not Is_Feasible (Model, Other, 0.0) then
         return;
      end if;
      Lemma_Times_Monotonic (0.0, Exact (Slack), Bound);
      Lemma_Weak_Duality
        (Model, No_Cost (Model), Oriented (Minimize, Farkas), Other,
         Exact (Slack) * Bound);
      for J in 1 .. Model.Num_Vars loop
         pragma Loop_Invariant (Dot (No_Cost (Model), Other, J) = 0.0);
      end loop;
      pragma Assert (Exact (Slack) * Bound * Total >= Bound);
      Lemma_Associates (Exact (Slack), Bound, Total);
      pragma Assert (Bound * (Exact (Slack) * Total) >= Bound);
      if Exact (Slack) * Total < 1.0 then
         Lemma_Distributes (1.0, Exact (Slack) * Total, Bound);
         pragma Assert (Bound * (1.0 - Exact (Slack) * Total) > 0.0);
         pragma Assert (False);
      end if;
   end Theorem_Infeasible;

   -----------------------
   -- Theorem_Unbounded --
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
       (Model, Along (Exact (X), Exact (Ray), Step), Primal, Step * Drift)
   is
      From   : constant Real_Vector := Exact (X);
      Dir    : constant Real_Vector := Exact (Ray);
      Change : Real;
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
      Lemma_Distributes (0.0, Drift, Step);
      for I in 1 .. Model.Num_Rows loop
         Change := Row_Product (Model.A, I, Dir, Model.Num_Vars);
         Lemma_Row_Along (Model.A, I, From, Dir, Step);
         if Has_Lower (Model.Row_Min (I)) then
            Lemma_Times_Monotonic (0.0 - Drift, Change, Step);
            pragma Assert (Step * Change >= 0.0 - Step * Drift);
            pragma Assert
              (Row_Product (Model.A, I, From, Model.Num_Vars)
                 >= Lower_Limit (Model.Row_Min (I), Primal));
         end if;
         if Has_Upper (Model.Row_Max (I)) then
            Lemma_Times_Monotonic (Change, Drift, Step);
            pragma Assert (Step * Change <= Step * Drift);
            pragma Assert
              (Row_Product (Model.A, I, From, Model.Num_Vars)
                 <= Upper_Limit (Model.Row_Max (I), Primal));
         end if;
         pragma Assert
           (Row_Product
              (Model.A, I, Along (From, Dir, Step), Model.Num_Vars)
              = Row_Product (Model.A, I, From, Model.Num_Vars)
                  + Step * Change);
         pragma Loop_Invariant
           (for all K in 1 .. I =>
              (if Has_Lower (Model.Row_Min (K))
               then Row_Product
                      (Model.A, K, Along (From, Dir, Step), Model.Num_Vars)
                    >= Lower_Limit (Model.Row_Min (K), Primal)
                         - Step * Drift)
              and then
              (if Has_Upper (Model.Row_Max (K))
               then Row_Product
                      (Model.A, K, Along (From, Dir, Step), Model.Num_Vars)
                    <= Upper_Limit (Model.Row_Max (K), Primal)
                         + Step * Drift));
      end loop;
   end Lemma_Step_Inside;

   procedure Theorem_Unbounded
     (Model  : Dense_Problem;
      X, Ray : Vector;
      Slack  : Tolerances;
      Step   : Real)
   is
      Rate : constant Real := Descent (Model, Ray);
   begin
      Lemma_Dot_Along (Min_Cost (Model), Exact (X), Exact (Ray), Step);
      Lemma_Distributes
        (0.0, Dot (Min_Cost (Model), Exact (Ray), Model.Num_Vars), Step);
      Lemma_Step_Inside
        (Model, X, Ray, Exact (Slack.Primal), Exact (Slack.Dual) * Rate,
         Step);
      Lemma_Associates (Step, Exact (Slack.Dual), Rate);
      pragma Assert
        (Step * (Exact (Slack.Dual) * Rate)
           = Exact (Slack.Dual) * (Step * Rate));
   end Theorem_Unbounded;

   ------------------------
   -- Theorem_QP_Optimal --
   ------------------------

   procedure Lemma_Nonnegative (X : Finite_Float)
   with
     Global => null,
     Pre    => X >= 0.0,
     Post   => Exact (X) >= 0.0
   is
   begin
      null;
   end Lemma_Nonnegative;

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
     (Model  : Quadratic_Problem;
      Answer : Solution;
      Slack  : Tolerances;
      Other  : Real_Vector)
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
      Lemma_Nonnegative (Slack.Dual);
      Lemma_Weak_Duality
        (Model.Linear, G, Oriented (Minimize, Answer.Row_Dual), Other,
         Exact (Slack.Dual));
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
     (Model  : Quadratic_Problem;
      X, Ray : Vector;
      Slack  : Tolerances;
      Step   : Real)
   is
      Rate  : constant Real := Descent (Model, X, Ray);
      Share : constant Real := Exact (Slack.Dual);
      Fall  : constant Real := Step * Rate;
      Bend  : constant Real := Curvature (Model, Exact (Ray));
   begin
      Lemma_Objective_Along (Model, Exact (X), Exact (Ray), Step);
      Lemma_Distributes
        (0.0,
         Dot (Gradient (Model, Exact (X)), Exact (Ray), Model.Num_Vars),
         Step);
      pragma Assert
        (Step * Dot (Gradient (Model, Exact (X)), Exact (Ray),
                     Model.Num_Vars)
           = 0.0 - Fall);

      --  Step * (Step * Bend) <= Share * Fall * Fall
      Lemma_Times_Monotonic (Bend, Share * Rate * Rate, Step);
      Lemma_Times_Monotonic
        (Step * Bend, Step * (Share * Rate * Rate), Step);
      Lemma_Associates (Step, Share * Rate, Rate);
      Lemma_Associates (Step, Share * Rate, Fall);
      Lemma_Associates (Share, Rate, Step);
      Lemma_Associates (Step, Share, Rate);
      pragma Assert (Step * (Share * Rate * Rate) = Share * Rate * Fall);
      pragma Assert (Step * (Share * Rate * Fall) = Share * Fall * Fall);
      pragma Assert (Step * (Step * Bend) <= Share * Fall * Fall);

      Lemma_Step_Inside
        (Model.Linear, X, Ray, Exact (Slack.Primal), Share * Rate, Step);
      pragma Assert (Step * (Share * Rate) = Share * Fall);
   end Theorem_QP_Unbounded;

end Optimization.Spec.Lemmas;
