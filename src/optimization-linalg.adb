pragma Ada_2022;

package body Optimization.Linalg
  with SPARK_Mode
is
   --  As in the specification
   pragma Assertion_Policy (Post => Ignore, Assert => Ignore);

   use Optimization.Spec;

   --  Half a unit in the last place, relative to a result and doubled so
   --  that it also covers the error relative to the exact value, and more
   --  than any error of a result too small to have one of that kind
   Unit : constant Long_Float := 2.0 ** (-52);
   Tiny : constant Long_Float := 2.0 ** (-1000);

   No_Enclosure : constant Enclosure := (0.0, 0.0, Valid => False);

   function Signed
     (Sense : Objective_Sense; Value : Finite_Float) return Finite_Float
   is
   begin
      if Sense = Minimize then
         return Value;
      end if;
      --  A change of the sign does not round.
      pragma Assert (Exact (-Value) = 0.0 - Exact (Value));
      return -Value;
   end Signed;

   function Magnitude (X : Finite_Float) return Radius is
   begin
      if X >= 0.0 then
         pragma Assert (Exact (X) >= 0.0);
         return X;
      end if;
      pragma Assert (Exact (X) <= 0.0);
      pragma Assert (Exact (-X) = 0.0 - Exact (X));
      return -X;
   end Magnitude;

   --  How far a rounded result can be from the exact one
   function Error (Computed : Long_Float) return Real is
     (Exact (Unit) * abs Exact (Computed) + Exact (Tiny))
   with Ghost, Global => null;

   function Product (A, B : Finite_Float) return Long_Float is (A * B)
   with
     Global => null,
     Post   => abs Product'Result <= 1.1E300
       and then abs (Exact (Product'Result) - Exact (A) * Exact (B))
                  <= Error (Product'Result);

   function Sum (A, B : Long_Float) return Long_Float is (A + B)
   with
     Global => null,
     Pre    => abs A <= 1.0E301 and then abs B <= 1.0E301,
     Post   => abs Sum'Result <= 2.1E301
       and then abs (Exact (Sum'Result) - (Exact (A) + Exact (B)))
                  <= Error (Sum'Result);

   --  More than X, by enough to cover the errors of a few operations that
   --  lead to X
   function Up (X : Long_Float) return Long_Float
   with
     Global => null,
     Pre    => X in 0.0 .. 1.0E300,
     Post   => Up'Result in 0.0 .. 1.1E300
       and then Exact (Up'Result)
                  >= Exact (X) + Exact (2.0 ** (-51)) * Exact (X)
                       + Exact (2.0 ** (-991))
   is
      Share : constant Long_Float := X * 2.0 ** (-50);
      Extra : constant Long_Float := Share + 2.0 ** (-989);
   begin
      pragma Assert
        (Exact (Share) >= Exact (2.0 ** (-50)) * Exact (X)
                            - Error (Share));
      pragma Assert
        (Exact (Extra) >= Exact (Share) + Exact (2.0 ** (-989))
                            - Error (Extra));
      return X + Extra;
   end Up;

   --  At least A + B
   function Sum_Up (A, B : Long_Float) return Long_Float is
     (Up (Sum (A, B)))
   with
     Global => null,
     Pre    => A in 0.0 .. 1.0E152 and then B in 0.0 .. 1.0E152,
     Post   => Sum_Up'Result in 0.0 .. 1.1E300
       and then Exact (Sum_Up'Result) >= Exact (A) + Exact (B);

   --  At least Error (P) + Error (T)
   function Error_Up (P, T : Finite_Float) return Long_Float is
     ((abs P + abs T) * 2.0 ** (-51) + 2.0 ** (-990))
   with
     Global => null,
     Post   => Error_Up'Result in 0.0 .. 1.0E150
       and then Exact (Error_Up'Result) >= Error (P) + Error (T);

   -----------------
   -- Add_Product --
   -----------------

   procedure Add_Product (E : in out Enclosure; A, B : Finite_Float) is
      P : constant Long_Float := Product (A, B);
      T : constant Long_Float := Sum (E.Mid, P);
      G : Long_Float;
   begin
      if A = 0.0 or else B = 0.0 then
         return;  --  no error at all, not even Tiny
      end if;
      if abs P > Finite_Float'Last or else abs T > Finite_Float'Last then
         E := No_Enclosure;
         return;
      end if;
      G := Sum_Up (E.Rad, Error_Up (P, T));
      pragma Assert (Exact (G) >= Exact (E.Rad) + Error (P) + Error (T));
      if G > Radius'Last then
         E := No_Enclosure;
      else
         E := (Mid => T, Rad => G, Valid => E.Valid);
      end if;
   end Add_Product;

   -----------
   -- Widen --
   -----------

   procedure Widen (E : in out Enclosure; A, B : Radius) is
      P : constant Long_Float := Product (A, B);
      G : Long_Float;
   begin
      if A = 0.0 or else B = 0.0 then
         return;
      end if;
      if P > Finite_Float'Last then
         E := No_Enclosure;
         return;
      end if;
      G := Sum_Up (P, Error_Up (P, 0.0));
      if G > Radius'Last then
         E := No_Enclosure;
         return;
      end if;
      G := Sum_Up (E.Rad, G);
      if G > Radius'Last then
         E := No_Enclosure;
      else
         E.Rad := G;
      end if;
   end Widen;

   ----------------
   -- Add_Scaled --
   ----------------

   procedure Add_Scaled
     (E : in out Enclosure; Factor : Finite_Float; V : Enclosure) is
   begin
      Add_Product (E, Factor, V.Mid);
      Widen (E, abs Factor, V.Rad);
      E.Valid := E.Valid and then V.Valid;
   end Add_Scaled;

   ------------------
   -- Product_Down --
   ------------------

   function Product_Down (A, B : Radius) return Radius is
      P : constant Long_Float := Product (A, B);
      R : constant Long_Float := P - Up (P * 2.0 ** (-50));
   begin
      pragma Assert (Exact (A) * Exact (B) >= 0.0);
      if R <= 0.0 then
         return 0.0;
      end if;
      pragma Assert (Exact (R) <= Exact (P) - Error (P));
      pragma Assert (Exact (R) <= Exact (A) * Exact (B));
      return (if R <= Radius'Last then R else Radius'Last);
   end Product_Down;

   ---------------
   -- Lower_End --
   ---------------

   function Lower_End (E : Enclosure) return Long_Float is
      D : constant Long_Float := Sum (E.Mid, -E.Rad);
      --  Larger than the error of D, and than what a check of this bound
      --  against the same enclosure adds
      Margin : constant Long_Float :=
        (abs E.Mid + E.Rad) * 2.0 ** (-47) + 2.0 ** (-980);
   begin
      return D - Margin;
   end Lower_End;

   -------------
   -- Add_Dot --
   -------------

   procedure Add_Dot
     (E : in out Enclosure; Sense : Objective_Sense;
      C : Coeff_Vector; X : Vector) is
   begin
      for J in X'Range loop
         Add_Product (E, Signed (Sense, C (J)), X (J));
         pragma Loop_Invariant
           (Has_Added
              (E, E'Loop_Entry,
               Spec.Dot (Oriented (Sense, C), Exact (X), J)));
      end loop;
   end Add_Dot;

   ---------------------
   -- Add_Row_Product --
   ---------------------

   procedure Add_Row_Product
     (E : in out Enclosure; A : Matrix; I : Positive; X : Vector) is
   begin
      for J in X'Range loop
         Add_Product (E, A (I, J), X (J));
         pragma Loop_Invariant
           (Has_Added
              (E, E'Loop_Entry, Spec.Row_Product (A, I, Exact (X), J)));
      end loop;
   end Add_Row_Product;

   -----------------------------
   -- Subtract_Column_Product --
   -----------------------------

   procedure Subtract_Column_Product
     (E : in out Enclosure; A : Matrix; J : Positive;
      Sense : Objective_Sense; Y : Vector) is
   begin
      for I in Y'Range loop
         declare
            Factor : constant Coeff_Float :=
              (if Sense = Minimize then -A (I, J) else A (I, J));
         begin
            pragma Assert
              (Exact (Factor) * Exact (Y (I))
                 = 0.0 - Exact (A (I, J)) * Oriented (Sense, Y) (I));
            Add_Product (E, Factor, Y (I));
         end;
         pragma Loop_Invariant
           (Has_Added
              (E, E'Loop_Entry,
               0.0 - Spec.Column_Product (A, J, Oriented (Sense, Y), I)));
      end loop;
   end Subtract_Column_Product;

   -----------
   -- Sizes --
   -----------

   procedure Add_Dot_Size
     (E : in out Enclosure; Sense : Objective_Sense;
      C : Coeff_Vector; X : Vector) is
   begin
      for J in X'Range loop
         Add_Product (E, Magnitude (C (J)), Magnitude (X (J)));
         pragma Loop_Invariant
           (Has_Added
              (E, E'Loop_Entry,
               Spec.Dot (Sizes (Oriented (Sense, C)), Sizes (Exact (X)),
                         J)));
      end loop;
   end Add_Dot_Size;

   procedure Add_Row_Size
     (E : in out Enclosure; A : Matrix; I : Positive; X : Vector) is
   begin
      for J in X'Range loop
         Add_Product (E, Magnitude (A (I, J)), Magnitude (X (J)));
         pragma Loop_Invariant
           (Has_Added
              (E, E'Loop_Entry, Spec.Row_Size (A, I, Exact (X), J)));
      end loop;
   end Add_Row_Size;

   procedure Add_Column_Size
     (E : in out Enclosure; A : Matrix; J : Positive;
      Sense : Objective_Sense; Y : Vector) is
   begin
      for I in Y'Range loop
         Add_Product (E, Magnitude (A (I, J)), Magnitude (Y (I)));
         pragma Loop_Invariant
           (Has_Added
              (E, E'Loop_Entry,
               Spec.Column_Size (A, J, Oriented (Sense, Y), I)));
      end loop;
   end Add_Column_Size;

end Optimization.Linalg;
