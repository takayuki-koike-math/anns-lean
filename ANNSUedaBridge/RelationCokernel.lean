module

public import ANNSUedaBridge.Relation271

/-! # ANNS IV.1.28. Class relations in the LF cokernel. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open DirectSum
open scoped Sequence QuotientGroup
namespace Differential
variable {B A : Sequence} (D : Differential B A)

abbrev relations := D.relation.toLinearMap.range

abbrev Cokernel := A.SumSpace ⧸ D.relations

def node (i : ℕ) : A.E i →ₗ[ℂ] D.Cokernel := D.relations.mkQ.comp (A.single i)

theorem node_continuous (i : ℕ) : Continuous (D.node i) :=
  D.relations.continuous_mkQ.comp (A.continuous_single i)

theorem node_step (i : ℕ) (x : A.E i) :
    D.node (i+1) (A.move i (i+1) (Nat.le_succ i) x) = D.node i x := by
  symm
  apply sub_eq_zero.mp
  change D.relations.mkQ (A.single i x) - D.relations.mkQ (A.single (i+1) (A.move i (i+1) (Nat.le_succ i) x)) = _
  rw [← map_sub]
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(A.paired B).single i (x,0),?_⟩
  change D.relation _ = _
  rw [D.relation_apply,map_zero,map_zero,add_zero]

theorem node_move (i j : ℕ) (l : i ≤ j) (x : A.E i) :
    D.node j (A.move i j l x) = D.node i x := by
  induction j,l using Nat.le_induction with
  | base => rw [A.same]
  | succ j l ih => rw [← A.chain i j _ l (Nat.le_succ j),D.node_step,ih]

theorem node_boundary (i : ℕ) (b : B.E i) : D.node i (D.d i b) = 0 := by
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  refine ⟨(A.paired B).single i (0,b),?_⟩
  change D.relation _ = _
  rw [D.relation_apply,map_zero,map_zero,map_zero,sub_zero,zero_add]

end Differential

end
end ANNS.ChapterIV.JetTopology
