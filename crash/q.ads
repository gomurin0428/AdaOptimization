with Ada.Finalization;
package Q with Ghost is
   type Cursor is new Ada.Finalization.Controlled with null record;
   type Set is null record
     with Iterable =>
       (First => First, Next => Next, Has_Element => Has_Element);
   function First (S : Set) return Cursor;
   function Next (S : Set; C : Cursor) return Cursor is (C);
   function Has_Element (S : Set; C : Cursor) return Boolean;
end Q;
