pragma Ada_2022;  --  A caller's project may be Ada 2012.

--  Proof only: no build generates code for these lemmas, and only ignored
--  code calls them.
pragma Assertion_Policy (Ghost => Ignore);

--  Theorems about Optimization.Spec.Flow: why its certificates prove that no
--  other assignment and no other flow is cheaper
package Optimization.Spec.Flow.Lemmas
  with Ghost, SPARK_Mode, Always_Terminates
is
   --  An answer that Proves_Least costs no more than any other assignment.
   procedure Theorem_Least_Assignment
     (Cost : Cost_Matrix; Answer : Assignment; Other : Match_Vector)
   with
     Global => null,
     Pre    => Same_Shape (Cost, Answer)
       and then Proves_Least (Cost, Answer)
       and then Other'First = 1 and then Other'Last = Answer.Num_Rows
       and then Is_Assignment (Other, Answer.Num_Cols),
     Post   => Big (Answer.Total)
       <= Assignment_Cost (Cost, Other, Answer.Num_Rows);

   --  An answer that Proves_Least_Flow costs no more than any other flow.
   procedure Theorem_Least_Flow
     (Net : Network; Answer : Flow_Solution; Other : Flow_Vector)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Same_Shape (Net, Answer)
       and then Proves_Least_Flow (Net, Answer)
       and then Is_Flow (Net, Other),
     Post   => Big (Answer.Total) <= Flow_Cost (Net, Other, Net.Num_Arcs);

   --  A network with a cut that Proves_No_Flow has no flow.
   procedure Theorem_No_Flow
     (Net : Network; Cut : Node_Set; Other : Flow_Vector)
   with
     Global => null,
     Pre    => Is_Valid (Net)
       and then Cut'First = 1 and then Cut'Last = Net.Num_Nodes
       and then Proves_No_Flow (Net, Cut),
     Post   => not Is_Flow (Net, Other);

end Optimization.Spec.Flow.Lemmas;
