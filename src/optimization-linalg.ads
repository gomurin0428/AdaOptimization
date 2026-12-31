pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Spec;
with Optimization.Types;

--  Sums of products in floating point, with a bound on their rounding error.
--
--  An Enclosure is a computed value and a radius that surely contains the
--  exact one. Its operations add the largest error that rounding to nearest
--  can make, rounded up, so that a comparison on an Enclosure decides about
--  the exact value. The proof takes each operation as rounded on its own:
--  every project here compiles with -ffp-contract=off, and 32-bit x86 needs
--  SSE2 arithmetic.
package Optimization.Linalg
  with SPARK_Mode, Always_Terminates
is
   --  These postconditions are proved like all others, but the test build
   --  does not run them: exact arithmetic for every product takes too long.
   --  tests/certificate_tests.adb runs them for some.
   pragma Assertion_Policy (Post => Ignore);

   use Optimization.Types;
   use type Spec.Real;

   --  A cost or a multiplier of the user's problem as one of a minimization,
   --  or the other way round
   function Signed
     (Sense : Objective_Sense; Value : Finite_Float) return Finite_Float
   with
     Global => null,
     Post   => Spec.Exact (Signed'Result) = Spec.Oriented (Sense, Value)
       and then abs Signed'Result = abs Value;

   subtype Radius is Long_Float range 0.0 .. Finite_Float'Last;

   function Magnitude (X : Finite_Float) return Radius
   with
     Global => null,
     Post   => Spec.Exact (Magnitude'Result) = abs Spec.Exact (X);

   --  Valid is False once a value left the range of Finite_Float; nothing is
   --  known about the exact value then.
   type Enclosure is record
      Mid   : Finite_Float;
      Rad   : Radius;
      Valid : Boolean;
   end record;

   function Encloses (E : Enclosure; Value : Spec.Real) return Boolean is
     (if E.Valid
      then abs (Spec.Exact (E.Mid) - Value) <= Spec.Exact (E.Rad))
   with Ghost, Global => null;

   function Enclosure_Of (X : Finite_Float) return Enclosure is
     ((Mid => X, Rad => 0.0, Valid => True))
   with
     Global => null,
     Post   => Encloses (Enclosure_Of'Result, Spec.Exact (X));

   function Opposite (E : Enclosure) return Enclosure is
     ((Mid => -E.Mid, Rad => E.Rad, Valid => E.Valid))
   with
     Global => null,
     Post   => Spec.Exact (Opposite'Result.Mid) = 0.0 - Spec.Exact (E.Mid);

   --  E, which has grown from Before, encloses what Before enclosed plus
   --  Change. The radius grows by at least the error of the new middle, so
   --  that such steps follow one another.
   function Has_Added
     (E, Before : Enclosure; Change : Spec.Real) return Boolean
   is
     (if E.Valid
      then Before.Valid
        and then abs (Spec.Exact (E.Mid) - Spec.Exact (Before.Mid) - Change)
                   <= Spec.Exact (E.Rad) - Spec.Exact (Before.Rad))
   with Ghost, Global => null;

   --  E + A * B
   procedure Add_Product (E : in out Enclosure; A, B : Finite_Float)
   with
     Global => null,
     Post   => Has_Added (E, E'Old, Spec.Exact (A) * Spec.Exact (B));

   --  The same middle with a radius larger by at least A * B
   procedure Widen (E : in out Enclosure; A, B : Radius)
   with
     Global => null,
     Post   =>
       (if E.Valid
        then E'Old.Valid
          and then E.Mid = E'Old.Mid
          and then Spec.Exact (E.Rad) >=
            Spec.Exact (E'Old.Rad) + Spec.Exact (A) * Spec.Exact (B));

   --  E + Factor * V, for every value that V encloses
   --  (Lemma_Scaled_Distance)
   procedure Add_Scaled
     (E : in out Enclosure; Factor : Finite_Float; V : Enclosure)
   with
     Global => null,
     Post   =>
       (if E.Valid
        then E'Old.Valid and then V.Valid
          and then
            abs (Spec.Exact (E.Mid) - Spec.Exact (E'Old.Mid)
                   - Spec.Exact (Factor) * Spec.Exact (V.Mid))
              + abs Spec.Exact (Factor) * Spec.Exact (V.Rad)
            <= Spec.Exact (E.Rad) - Spec.Exact (E'Old.Rad));

   --  The exact value is surely zero or more.
   function Surely_Nonnegative (E : Enclosure) return Boolean is
     (E.Valid and then E.Mid >= E.Rad)
   with
     Global => null,
     Post   => (if Surely_Nonnegative'Result
                then Spec.Exact (E.Mid) >= Spec.Exact (E.Rad));

   --  A float that the exact value surely does not go below
   function Lower_End (E : Enclosure) return Long_Float
   with
     Global => null,
     Pre    => E.Valid,
     Post   => abs Lower_End'Result <= 1.0E151
       and then Spec.Exact (Lower_End'Result)
                  <= Spec.Exact (E.Mid) - Spec.Exact (E.Rad);

   --  A float that is surely not above the exact product
   function Product_Down (A, B : Radius) return Radius
   with
     Global => null,
     Post   => Spec.Exact (Product_Down'Result)
       <= Spec.Exact (A) * Spec.Exact (B);

   ------------------------
   -- Products of arrays --
   ------------------------

   --  E + C * X, with the signs of C for minimization
   procedure Add_Dot
     (E : in out Enclosure; Sense : Objective_Sense;
      C : Coeff_Vector; X : Vector)
   with
     Global => null,
     Pre    => C'First = 1 and then X'First = 1 and then C'Last = X'Last
       and then X'Last in Dimension,
     Post   => Has_Added
       (E, E'Old,
        Spec.Dot (Spec.Oriented (Sense, C), Spec.Exact (X), X'Last));

   --  E + row I of A * X
   procedure Add_Row_Product
     (E : in out Enclosure; A : Matrix; I : Positive; X : Vector)
   with
     Global => null,
     Pre    => A'First (2) = 1 and then X'First = 1
       and then A'Last (2) = X'Last and then X'Last in Dimension
       and then I in A'Range (1),
     Post   => Has_Added
       (E, E'Old, Spec.Row_Product (A, I, Spec.Exact (X), X'Last));

   --  E - column J of A * Y, with the signs of Y for minimization
   procedure Subtract_Column_Product
     (E : in out Enclosure; A : Matrix; J : Positive;
      Sense : Objective_Sense; Y : Vector)
   with
     Global => null,
     Pre    => A'First (1) = 1 and then Y'First = 1
       and then A'Last (1) = Y'Last and then Y'Last in Dimension
       and then J in A'Range (2),
     Post   => Has_Added
       (E, E'Old,
        0.0 - Spec.Column_Product
                (A, J, Spec.Oriented (Sense, Y), Y'Last));

   --  The same with the sizes of all products, which only add up

   procedure Add_Dot_Size
     (E : in out Enclosure; Sense : Objective_Sense;
      C : Coeff_Vector; X : Vector)
   with
     Global => null,
     Pre    => C'First = 1 and then X'First = 1 and then C'Last = X'Last
       and then X'Last in Dimension,
     Post   => Has_Added
       (E, E'Old,
        Spec.Dot (Spec.Sizes (Spec.Oriented (Sense, C)),
                  Spec.Sizes (Spec.Exact (X)), X'Last));

   procedure Add_Row_Size
     (E : in out Enclosure; A : Matrix; I : Positive; X : Vector)
   with
     Global => null,
     Pre    => A'First (2) = 1 and then X'First = 1
       and then A'Last (2) = X'Last and then X'Last in Dimension
       and then I in A'Range (1),
     Post   => Has_Added
       (E, E'Old, Spec.Row_Size (A, I, Spec.Exact (X), X'Last));

   procedure Add_Column_Size
     (E : in out Enclosure; A : Matrix; J : Positive;
      Sense : Objective_Sense; Y : Vector)
   with
     Global => null,
     Pre    => A'First (1) = 1 and then Y'First = 1
       and then A'Last (1) = Y'Last and then Y'Last in Dimension
       and then J in A'Range (2),
     Post   => Has_Added
       (E, E'Old,
        Spec.Column_Size (A, J, Spec.Oriented (Sense, Y), Y'Last));

end Optimization.Linalg;
