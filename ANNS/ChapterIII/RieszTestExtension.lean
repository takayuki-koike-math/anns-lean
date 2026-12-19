module

public import ANNS.ChapterIII.TopHilbertEmbedding

/-! # ANNS III.2.113. The norm controlled Riesz representative of a functional on dense test vectors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology
open scoped InnerProductSpace ComplexConjugate LinearPMap

namespace ANNS.ChapterIII.L2Existence

variable {E F G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace E] [CompleteSpace F] [CompleteSpace G]

theorem riesz_dense {D : Type*} [AddCommGroup D] [Module ℂ D] (j : D →ₗ[ℂ] E)
    (hj : DenseRange j) (f : D →ₗ[ℂ] ℂ) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ v, ‖f v‖ ^ 2 ≤ C * ‖j v‖ ^ 2) :
    ∃ x : E, ‖x‖ ^ 2 ≤ C ∧ ∀ v, ⟪x,j v⟫_ℂ = f v := by
  have h (v : D) : ‖f v‖ ≤ Real.sqrt C * ‖j v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hc]
    exact hb v
  let x := (InnerProductSpace.toDual ℂ E).symm (f.extendOfNorm j)
  refine ⟨x,?_,fun v ↦ ?_⟩
  · rw [show ‖x‖ = ‖f.extendOfNorm j‖ from (InnerProductSpace.toDual ℂ E).symm.norm_map _]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((f.extendOfNorm j).opNorm_le_bound (Real.sqrt_nonneg C)
        (LinearMap.norm_extendOfNorm_apply_le hj _ h)) 2).trans_eq (Real.sq_sqrt hc)
  · rw [InnerProductSpace.toDual_symm_apply]
    exact LinearMap.extendOfNorm_eq hj ⟨_,h⟩ v

end ANNS.ChapterIII.L2Existence
