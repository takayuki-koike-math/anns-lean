module

public import ANNSUedaBridge.RelationMaps
public import ANNSUedaBridge.PanelStageHomeo

/-! # ANNS IV.1.28. Topological identification of the LF cokernel with the quotient in (278). -/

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

theorem to_from (z : D.Quot) : D.toLimit (D.fromLimit z) = z := by
  obtain ⟨u,rfl⟩ := D.boundaries.mkQ_surjective z
  obtain ⟨i,x,rfl⟩ := A.represents u
  rw [D.fromLimit_apply,D.toLimit_node]

theorem from_to (z : D.Cokernel) : D.fromLimit (D.toLimit z) = z := by
  obtain ⟨x,rfl⟩ := D.relations.mkQ_surjective z
  induction x using A.sum_induction with
  | hz => simp only [map_zero]
  | hs i x =>
    change D.fromLimit (D.toLimit (D.node i x)) = D.node i x
    rw [D.toLimit_node,D.fromLimit_apply]
  | ha x y hx hy => rw [map_add,map_add,map_add,hx,hy]

theorem continuous_toLimit : Continuous D.toLimit := by
  let _ := D.convex
  apply D.relations.isQuotientMap_mkQ.continuous_iff.mpr
  exact A.continuous_assemble (fun i => D.boundaries.mkQ.comp (A.leg i))
    (fun i => D.boundaries.continuous_mkQ.comp (A.continuous i))

theorem convex_cokernel : PolynormableSpace ℂ D.Cokernel := by
  let _ := Panels.complex_polynormable A.SumSpace
  exact (ANNS.Frechet.quotient_withSeminorms (PolynormableSpace.withSeminorms ℂ A.SumSpace)
    D.relations).toPolynormableSpace

theorem continuous_fromLimit : Continuous D.fromLimit := by
  let _ := D.convex_cokernel
  apply D.boundaries.isQuotientMap_mkQ.continuous_iff.mpr
  exact A.continuous_descend D.node D.node_continuous D.node_move

/-- The canonical comparison preserves the quotient topologies.
Neither construction requires a closed range. -/
def cokernelIso : D.Cokernel ≃L[ℂ] D.Quot where
  toLinearMap := D.toLimit
  invFun := D.fromLimit
  left_inv := D.from_to
  right_inv := D.to_from
  continuous_toFun := D.continuous_toLimit
  continuous_invFun := D.continuous_fromLimit

theorem cokernelIso_apply (i : ℕ) (x : A.E i) :
    D.cokernelIso (D.node i x) = D.boundaries.mkQ (A.leg i x) := D.toLimit_node i x

end Differential

end
end ANNS.ChapterIV.JetTopology
