module

public import ANNSUedaBridge.AbelDecay

/-! # ANNS III.3.16. Decay with exponent 1 + 1/k on every inverse branch. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Fatou
variable {f E : ℂ → ℂ} {x y z w : ℂ} {R C p : ℝ} {n m k : ℕ} {ε : ℕ → ℝ}

variable {N : ℕ} {r : ℝ}

variable {a d e : ℂ} {F : ℂ → ℂ}
open Parabolic

theorem derivative_norm (k : ℕ) (d : ℂ) (hz : 0 < z.re) :
    ‖deriv (branch k d) z‖ =
      (‖d‖ * ‖(k:ℂ)⁻¹‖) * (‖z‖ ^ (1 + (k:ℝ)⁻¹))⁻¹ := by
  have t := half_ne (R:=0) (z:=z) le_rfl hz
  rw [(branch_derivative k d hz).deriv,norm_mul,norm_mul,branch_norm _ _ t,norm_neg,norm_inv z,
    Real.rpow_add (norm_pos_iff.mpr t),Real.rpow_one,mul_inv]
  ring

theorem derivative_error (k : ℕ) (d : ℂ) (hE : AnalyticAt ℂ E 0) (hk : 0 < k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in right, AnalyticAt ℂ (E ∘ branch k d) z ∧
      ‖deriv (E ∘ branch k d) z‖ ≤ C * (‖z‖ ^ (1 + (k:ℝ)⁻¹))⁻¹ := by
  let B := ‖deriv E 0‖ + 1
  have b : ‖deriv E 0‖ < B := lt_add_one _
  refine ⟨B * (‖d‖ * ‖(k:ℂ)⁻¹‖),by unfold B; positivity,?_⟩
  have u := hE.deriv.continuousAt.norm.eventually (gt_mem_nhds b)
  filter_upwards [half_right 0,(branch_limit hk d).eventually hE.eventually_analyticAt,
    (branch_limit hk d).eventually u] with z hz hv ht
  have ha := branch_regular k d (z:=z) hz
  refine ⟨hv.comp ha,?_⟩
  rw [deriv_comp _ hv.differentiableAt ha.differentiableAt,norm_mul,derivative_norm k d hz,
    mul_assoc B]
  exact mul_le_mul_of_nonneg_right ht.le (by positivity)

end Fatou
end
end ANNS.ChapterIII.Dynamics
