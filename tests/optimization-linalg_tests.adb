pragma Ada_2022;

with Optimization.Linalg;
with Optimization.Spec;
with Optimization.Types;
with Test_Support;

package body Optimization.Linalg_Tests is
   use Optimization.Linalg;
   use Optimization.Types;
   use Test_Support;

   --  The test build does not run the postconditions of Optimization.Linalg,
   --  so that they are repeated here.
   procedure Test_Enclosures is
      use type Spec.Real;

      --  Now and then, a product is too small for all or any of its digits.
      function Any return Finite_Float is
        ((Real - 0.5)
           * 10.0 ** (if Chance (10) then Int (-180, -140)
                      else Int (-20, 20)));

      E, Before : Enclosure;
      A, B      : Finite_Float;
      R, Q      : Radius;
      N         : constant := 5;
      M         : Matrix (1 .. N, 1 .. N);
      X         : Vector (1 .. N);
      C         : Coeff_Vector (1 .. N);
   begin
      for Number in 1 .. 60 loop
         E := Enclosure_Of (Any);
         for K in 1 .. 5 loop
            Before := E;
            A := Any;
            B := Any;
            Add_Product (E, A, B);
            Check (E.Valid, "a sum of products out of range");
            pragma Assert
              (Has_Added (E, Before, Spec.Exact (A) * Spec.Exact (B)));
         end loop;
         Check (E.Rad <= 1.0E-13 * 10.0 ** 41, "a radius without measure");
         Check (Lower_End (E) <= E.Mid - E.Rad, "a lower end that is higher");
         pragma Assert
           (Spec.Exact (Lower_End (E))
              <= Spec.Exact (E.Mid) - Spec.Exact (E.Rad));

         Before := E;
         R := abs Any;
         Q := abs Any;
         Widen (E, R, Q);
         pragma Assert
           (Spec.Exact (E.Rad)
              >= Spec.Exact (Before.Rad) + Spec.Exact (R) * Spec.Exact (Q));
         pragma Assert
           (Spec.Exact (Product_Down (R, Q))
              <= Spec.Exact (R) * Spec.Exact (Q));
         Check (Product_Down (R, Q) >= R * Q * (1.0 - 1.0E-14)
                or else R * Q <= 1.0E-280,
                "a product that is much too small");

         E := Enclosure_Of (1.0);
         Add_Scaled (E, A, Before);
         pragma Assert
           (abs (Spec.Exact (E.Mid) - 1.0
                   - Spec.Exact (A) * Spec.Exact (Before.Mid))
              + abs Spec.Exact (A) * Spec.Exact (Before.Rad)
            <= Spec.Exact (E.Rad));

         --  Sums of products of arrays
         for I in 1 .. N loop
            X (I) := Any;
            C (I) := (Real - 0.5) * 10.0 ** Int (-10, 10);
            for J in 1 .. N loop
               M (I, J) := (Real - 0.5) * 10.0 ** Int (-10, 10);
            end loop;
         end loop;
         E := Enclosure_Of (0.0);
         Add_Dot (E, Maximize, C, X);
         pragma Assert
           (Encloses
              (E, Spec.Dot (Spec.Oriented (Maximize, C), Spec.Exact (X), N)));
         E := Enclosure_Of (0.0);
         Add_Row_Product (E, M, 2, X);
         pragma Assert
           (Encloses (E, Spec.Row_Product (M, 2, Spec.Exact (X), N)));
         E := Enclosure_Of (0.0);
         Subtract_Column_Product (E, M, 3, Minimize, X);
         pragma Assert
           (Encloses
              (E,
               0.0 - Spec.Column_Product
                       (M, 3, Spec.Oriented (Minimize, X), N)));
      end loop;
   end Test_Enclosures;

   --  Nothing is known about a value that may have left the range. Each of
   --  these goes past one limit only.
   procedure Test_Range is
      Last : constant Finite_Float := Finite_Float'Last;
      E    : Enclosure;
      Sign : Finite_Float := 1.0;

      --  Is E + A * B in range?
      function Has_Sum
        (Mid : Finite_Float; Rad : Radius; A, B : Finite_Float) return Boolean
      is
         Next : Enclosure := (Mid, Rad, Valid => True);
      begin
         Add_Product (Next, A, B);
         return Next.Valid;
      end Has_Sum;

      --  Is a radius that grows by A * B?
      function Has_Radius (Rad, A, B : Radius) return Boolean is
         Next : Enclosure := (1.0, Rad, Valid => True);
      begin
         Widen (Next, A, B);
         return Next.Valid;
      end Has_Radius;
   begin
      for Number in 1 .. 2 loop
         Check (Has_Sum (0.4 * Sign * Last, 0.0, 0.5 * Sign * Last, 1.0),
                "a large sum");
         Check (not Has_Sum (0.9 * Sign * Last, 0.0, 0.9 * Sign * Last, 1.0),
                "a sum beyond the range");
         Check (not Has_Sum (-Sign * Last, 0.0, 1.5E75 * Sign, 1.0E75),
                "a product beyond the range in a sum within it");
         Check (not Has_Sum (0.0, Last, Sign, 1.0),
                "a sum with a radius beyond the range");
         Sign := -1.0;
      end loop;

      Check (Has_Radius (0.4 * Last, 0.5 * Last, 1.0), "a large radius");
      Check (not Has_Radius (0.0, 1.0E100, 1.0E100),
             "a product beyond the range as a radius");
      Check (not Has_Radius (0.0, Last, 1.0),
             "a product that leaves the range when it is rounded up");
      Check (not Has_Radius (0.9 * Last, 0.9 * Last, 1.0),
             "a radius beyond the range");

      Check (Product_Down (1.0E100, 1.0E100) = Last,
             "the lower end of a product beyond the range");
      Check (Product_Down (1.0E-200, 1.0E-200) = 0.0,
             "the lower end of a product too small for a float");

      --  What is unknown stays so, and so does all that contains it.
      for Is_Known in Boolean loop
         E := (2.0, 1.0, Valid => Is_Known);
         Check (Opposite (E).Valid = Is_Known
                and then Surely_Nonnegative (E) = Is_Known, "its sign");
         Add_Product (E, 1.0, 1.0);
         Check (E.Valid = Is_Known, "a product more");
         Widen (E, 1.0, 1.0);
         Check (E.Valid = Is_Known, "a wider radius");
         for Is_Added_Known in Boolean loop
            E.Valid := Is_Known;
            Add_Scaled (E, 1.0, (2.0, 1.0, Valid => Is_Added_Known));
            Check (E.Valid = (Is_Known and then Is_Added_Known),
                   "another enclosure more");
         end loop;
      end loop;
      Check (not Surely_Nonnegative ((1.0, 2.0, Valid => False)),
             "the sign of an unknown value that could be negative");
   end Test_Range;

   procedure Run is
   begin
      Test_Enclosures;
      Test_Range;
   end Run;

end Optimization.Linalg_Tests;
