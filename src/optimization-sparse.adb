pragma Ada_2022;

package body Optimization.Sparse
  with SPARK_Mode
is
   function Is_Same_Column
     (S : Sparse_Matrix; A : Matrix; J : Index) return Boolean
   is
   begin
      return
        (for all K in 1 .. S.Num_Entries =>
           (if Is_In_Column (S, K, J) then A (S.Row (K), J) = S.Value (K)))
        and then
        (for all I in 1 .. S.Num_Rows =>
           (if not Has_Entry (S, I, J) then A (I, J) = 0.0));
   end Is_Same_Column;

   --  Column J of A, so far zeros, becomes that of S; the others stay.
   procedure Unpack_Column (S : Sparse_Matrix; J : Index; A : in out Matrix)
   with
     Global => null,
     Pre    => Is_Well_Formed (S) and then J <= S.Num_Cols
       and then A'First (1) = 1 and then A'Last (1) = S.Num_Rows
       and then A'First (2) = 1 and then A'Last (2) = S.Num_Cols
       and then (for all I in 1 .. S.Num_Rows => A (I, J) = 0.0),
     Post   => Is_Same_Column (S, A, J)
       and then
       (for all I in 1 .. S.Num_Rows =>
          (for all C in 1 .. S.Num_Cols =>
             (if C /= J then A (I, C) = A'Old (I, C))))
   is
      First : constant Positive := S.Col_End (J - 1) + 1;
   begin
      for K in First .. S.Col_End (J) loop
         A (S.Row (K), J) := S.Value (K);
         pragma Assert (Is_In_Column (S, K, J));
         pragma Assert (Has_Entry (S, S.Row (K), J));

         --  The rows of a column increase, so that no entry comes on top of
         --  another one.
         pragma Loop_Invariant
           (for all L in First .. K => S.Row (L) <= S.Row (K));
         pragma Loop_Invariant
           (for all L in First .. K => A (S.Row (L), J) = S.Value (L));
         pragma Loop_Invariant
           (for all I in 1 .. S.Num_Rows =>
              (if not Has_Entry (S, I, J) then A (I, J) = 0.0));
         pragma Loop_Invariant
           (for all I in 1 .. S.Num_Rows =>
              (for all C in 1 .. S.Num_Cols =>
                 (if C /= J then A (I, C) = A'Loop_Entry (I, C))));
      end loop;
   end Unpack_Column;

   --  Columns 1 .. Last of A are those of S, since they were so Before.
   procedure Lemma_Columns_Stay
     (S : Sparse_Matrix; Before, A : Matrix; Last : Dimension)
   with
     Ghost,
     Global => null,
     Pre    => Is_Well_Formed (S) and then Last <= S.Num_Cols
       and then A'First (1) = 1 and then A'Last (1) = S.Num_Rows
       and then A'First (2) = 1 and then A'Last (2) = S.Num_Cols
       and then Before'First (1) = 1 and then Before'Last (1) = S.Num_Rows
       and then Before'First (2) = 1 and then Before'Last (2) = S.Num_Cols
       and then
       (for all C in 1 .. Last => Is_Same_Column (S, Before, C))
       and then
       (for all I in 1 .. S.Num_Rows =>
          (for all C in 1 .. Last => A (I, C) = Before (I, C))),
     Post   => (for all C in 1 .. Last => Is_Same_Column (S, A, C))
   is
   begin
      for C in 1 .. Last loop
         pragma Assert (Is_Same_Column (S, Before, C));
         for K in 1 .. S.Num_Entries loop
            pragma Assert (A (S.Row (K), C) = Before (S.Row (K), C));
            pragma Loop_Invariant
              (for all L in 1 .. K =>
                 (if Is_In_Column (S, L, C)
                  then A (S.Row (L), C) = S.Value (L)));
         end loop;
         pragma Assert (Is_Same_Column (S, A, C));
         pragma Loop_Invariant
           (for all D in 1 .. C => Is_Same_Column (S, A, D));
      end loop;
   end Lemma_Columns_Stay;

   procedure Unpack (S : Sparse_Matrix; A : out Matrix) is
   begin
      A := [others => [others => 0.0]];
      for J in 1 .. S.Num_Cols loop
         pragma Loop_Invariant
           (for all C in 1 .. J - 1 => Is_Same_Column (S, A, C));
         pragma Loop_Invariant
           (for all I in 1 .. S.Num_Rows =>
              (for all C in J .. S.Num_Cols => A (I, C) = 0.0));
         declare
            Before : constant Matrix := A with Ghost;
         begin
            Unpack_Column (S, J, A);
            Lemma_Columns_Stay (S, Before, A, J - 1);
         end;
      end loop;
   end Unpack;

end Optimization.Sparse;
