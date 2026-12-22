module

public import ANNSUedaBridge.ConvexDescent

/-! # ANNS IV.1.27–28. Topological criterion for an explicit direct limit. -/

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

namespace Sequence
variable (A : Sequence) {G : Type} [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    [PolynormableSpace ℂ G]

variable (q : ∀ i,A.E i →ₗ[ℂ] G)
    (compat : ∀ i j (l : i ≤ j) x,q j (A.move i j l x) = q i x)
    (surj : ∀ z,∃ i x,q i x = z)
    (vanish : ∀ i x,q i x = 0 → ∃ j,∃ l : i ≤ j,A.move i j l x = 0)

omit [TopologicalSpace G] [PolynormableSpace ℂ G] in
include surj vanish in
theorem bijective : Bijective (A.descend q compat) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨i,x,rfl⟩ := A.represents z
    rw [A.descend_apply]
    intro h
    obtain ⟨j,l,hj⟩ := vanish i x h
    rw [← A.leg_move l x,hj,map_zero]
  intro z
  obtain ⟨i,x,rfl⟩ := surj z
  exact ⟨_,A.descend_apply q compat i x⟩

def identify (surj : ∀ z,∃ i x,q i x = z)
    (vanish : ∀ i x,q i x = 0 → ∃ j,∃ l : i ≤ j,A.move i j l x = 0)
    (hc : ∀ i,Continuous (q i))
    (ht : ∀ f : G →ₗ[ℂ] A.Limit,(∀ i,Continuous (f.comp (q i))) → Continuous f) : A.Limit ≃L[ℂ] G := by
  let e := LinearEquiv.ofBijective (A.descend q compat) (A.bijective q compat surj vanish)
  refine { e with continuous_toFun := A.continuous_descend q hc compat, continuous_invFun := ?_ }
  apply ht e.symm.toLinearMap
  intro i
  have h : e.symm.toLinearMap.comp (q i) = A.leg i := by
    apply LinearMap.ext
    intro x
    change e.symm (q i x) = _
    rw [← A.descend_apply q compat]
    exact e.symm_apply_apply _
  rw [h]
  exact A.continuous i

end Sequence

end
end ANNS.ChapterIV.JetTopology
