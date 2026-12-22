module

public import ANNSUedaBridge.LimitRealization

/-! # ANNS IV.1.27–28. Comparison with the quotient topology after passage to the limit. -/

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

namespace Differential.Realization
variable {B A : Sequence} {D : Differential B A} {G : Type}
    [AddCommGroup G] [Module ℂ G] [TopologicalSpace G]
    (P : D.Realization G)

def factor : D.Quot →ₗ[ℂ] G := D.boundaries.liftQ P.project P.ker_project.ge

theorem factor_leg (i : ℕ) (x : A.E i) :
    P.factor (D.boundaries.mkQ (A.leg i x)) = P.q i x :=
  P.project_apply i x

theorem factor_bijective : Bijective P.factor := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z
    obtain ⟨u,rfl⟩ := D.boundaries.mkQ_surjective z
    intro hu
    exact (Submodule.Quotient.mk_eq_zero _).mpr (P.ker_project ▸
      (show u ∈ P.project.ker from hu))
  intro z
  obtain ⟨i,x,rfl⟩ := P.onto z
  exact ⟨_,P.factor_leg i x⟩

def linear : D.Quot ≃ₗ[ℂ] G := LinearEquiv.ofBijective P.factor P.factor_bijective

theorem continuous_inverse : Continuous P.linear.symm := by
  let _ := D.convex
  apply P.final P.linear.symm.toLinearMap
  intro i
  have h : P.linear.symm.toLinearMap.comp (P.q i) = D.boundaries.mkQ.comp (A.leg i) := by
    apply LinearMap.ext
    intro x
    change P.linear.symm (P.q i x) = _
    rw [← P.factor_leg]
    exact P.linear.symm_apply_apply _
  rw [h]
  exact D.boundaries.continuous_mkQ.comp (A.continuous i)

variable [PolynormableSpace ℂ G]

/-- IV.1.27. The quotient by the image, even when not closed. -/
def iso : D.Quot ≃L[ℂ] G := by
  refine { P.linear with continuous_invFun := P.continuous_inverse, continuous_toFun := ?_ }
  apply D.boundaries.isQuotientMap_mkQ.continuous_iff.mpr
  exact A.continuous_descend P.q P.continuous P.compat

theorem iso_apply (i : ℕ) (x : A.E i) :
    P.iso (D.boundaries.mkQ (A.leg i x)) = P.q i x := P.factor_leg i x

end Differential.Realization

end
end ANNS.ChapterIV.JetTopology
