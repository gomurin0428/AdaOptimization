pragma Ada_2022;  --  A caller's project may be Ada 2012.

with Optimization.Types;

--  From matrices with few entries to the dense ones of the problems
package Optimization.Sparse
  with SPARK_Mode, Always_Terminates
is
   pragma Assertion_Policy (Pre => Check);  --  in every build

   use Optimization.Types;

   --  Entry K of S belongs to column J.
   function Is_In_Column
     (S : Sparse_Matrix; K : Entry_Count; J : Index) return Boolean
   is
     (K in S.Col_End (J - 1) + 1 .. S.Col_End (J))
   with
     Global => null,
     Pre    => J <= S.Num_Cols;

   function Has_Entry (S : Sparse_Matrix; I, J : Index) return Boolean is
     (for some K in 1 .. S.Num_Entries =>
        Is_In_Column (S, K, J) and then S.Row (K) = I)
   with
     Ghost,
     Global => null,
     Pre    => J <= S.Num_Cols;

   --  Column J of A is that of S: its entries, and zeros everywhere else.
   function Is_Same_Column
     (S : Sparse_Matrix; A : Matrix; J : Index) return Boolean
   with
     Ghost,
     Global => null,
     Pre    => Is_Well_Formed (S) and then J <= S.Num_Cols
       and then A'First (1) = 1 and then A'Last (1) = S.Num_Rows
       and then A'First (2) = 1 and then A'Last (2) = S.Num_Cols,
     Post   => Is_Same_Column'Result =
       ((for all K in 1 .. S.Num_Entries =>
           (if Is_In_Column (S, K, J) then A (S.Row (K), J) = S.Value (K)))
        and then
        (for all I in 1 .. S.Num_Rows =>
           (if not Has_Entry (S, I, J) then A (I, J) = 0.0)));

   --  A becomes the same matrix as S.
   procedure Unpack (S : Sparse_Matrix; A : out Matrix)
   with
     Global => null,
     Pre    => Is_Well_Formed (S)
       and then A'First (1) = 1 and then A'Last (1) = S.Num_Rows
       and then A'First (2) = 1 and then A'Last (2) = S.Num_Cols,
     Post   => (for all J in 1 .. S.Num_Cols => Is_Same_Column (S, A, J));

end Optimization.Sparse;
