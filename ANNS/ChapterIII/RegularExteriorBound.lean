module

public import ANNS.ChapterIII.RegularTestDifferential

/-! # ANNS III.2.96. A uniform exterior derivative bound for products on compact chart subsets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5210000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option synthInstance.maxHeartbeats 550000
open scoped ContDiff
open Set
variable {k : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_form_bound {G : Type} [NormedAddCommGroup G]
    [NormedSpace ℝ G] [NormedSpace ℂ G] [IsScalarTower ℝ ℂ G]
    {F : E → G} {θ : E → ℂ} {y : E} {M : ℝ}
    (hF : DifferentiableAt ℝ F y) (ht : DifferentiableAt ℝ θ y)
    (h₀ : ‖F y‖ ≤ M) (h₁ : ‖fderiv ℝ F y‖ ≤ M) :
    ‖fderiv ℝ (θ • F) y‖ ≤ M * (‖θ y‖ + ‖fderiv ℝ θ y‖) := by
  have hs : ‖(fderiv ℝ θ y).smulRight (F y)‖ ≤ ‖fderiv ℝ θ y‖ * ‖F y‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.smulRight_apply,norm_smul,mul_right_comm]
    exact mul_le_mul_of_nonneg_right ((fderiv ℝ θ y).le_opNorm v) (norm_nonneg _)
  rw [fderiv_smul ht hF,mul_comm M,add_mul]
  apply (norm_add_le (θ y • fderiv ℝ F y) ((fderiv ℝ θ y).smulRight (F y))).trans
  apply add_le_add
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)
  · exact hs.trans (mul_le_mul_of_nonneg_left h₀ (norm_nonneg _))

theorem exterior_bound {F : E → (E [⋀^Fin k]→L[ℝ] ℂ)} {U L : Set (E)}
    (ho : IsOpen U) (hc : ContDiffOn ℝ ∞ F U) (hl : IsCompact L) (hi : L ⊆ U) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (θ : E → ℂ), ContDiff ℝ ∞ θ → ∀ y ∈ L,
      ‖extDeriv (θ • F) y‖ ≤ M * (‖θ y‖ + ‖fderiv ℝ θ y‖) := by
  obtain ⟨u,hu⟩ := hl.exists_bound_of_continuousOn (hc.continuousOn.mono hi)
  obtain ⟨v,hv⟩ := hl.exists_bound_of_continuousOn
    ((hc.continuousOn_fderiv_of_isOpen ho (by simp)).mono hi)
  let M := max 0 (max u v)
  let D := ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ (E) ℂ (n := k)
  obtain ⟨d,hd,hd'⟩ := ContinuousLinearMap.bound (𝕜 := ℝ) (𝕜₂ := ℝ)
    (E := E →L[ℝ] (E [⋀^Fin k]→L[ℝ] ℂ)) (F := E [⋀^Fin (k+1)]→L[ℝ] ℂ) D
  refine ⟨d * M,mul_nonneg hd.le (le_max_left _ _), fun θ ht y hy => ?_⟩
  rw [mul_assoc]
  exact (hd' (fderiv ℝ (θ • F) y)).trans (mul_le_mul_of_nonneg_left
    (fderiv_form_bound ((hc.differentiableOn (by simp)).differentiableAt
      (ho.mem_nhds (hi hy))) (ht.differentiable (by simp) y)
      ((hu y hy).trans (le_max_of_le_right (le_max_left _ _)))
      ((hv y hy).trans (le_max_of_le_right (le_max_right _ _)))) hd.le)

end ANNS.ChapterIII.RegularIntegration


