module

public import ANNS.ChapterIII.HardyFunction

/-! # ANNS III.1.24. Multipliers on the sphere -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate Pointwise
variable {ι : Type} [Fintype ι]

variable {f : W ι → ℂ} {P : FormalMultilinearSeries ℂ (W ι) ℂ} {r ρ : ℝ}

variable {b : W ι → ℂ} {M : ℝ}

theorem energy_mul_le (hr : 0 ≤ r) (hb : AnalyticOnNhd ℂ b (closedBall 0 r))
    (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (h : ∀ z : S ι, ‖b (r • z.val)‖ ≤ M) :
    energy r (b * f) ≤ M^2 * energy r f := by
  unfold energy
  rw [mul_left_comm (M^2),← integral_const_mul (M^2)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
  have hi (c : C(S ι,ℂ)) : Integrable (fun z ↦ ‖c z‖ ^ 2) (area ι) :=
    (c.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine integral_mono (hi (boundary hr (hb.mul hf))) ((hi (boundary hr hf)).const_mul _) ?_
  intro z
  simp only [Pi.mul_apply,norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h z) 2) (sq_nonneg _)

theorem energy_mul_eq (h : ∀ z : S ι, ‖b (r • z.val)‖ = M) :
    energy r (b * f) = M^2 * energy r f := by
  unfold energy
  rw [mul_left_comm (M^2),← integral_const_mul (M^2)]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by simp only [Pi.mul_apply,norm_mul,h,mul_pow])

theorem trace_mul_le (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hb : AnalyticOnNhd ℂ b (closedBall 0 r)) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (h : ∀ z : S ι, ‖b (r • z.val)‖ ≤ M) :
    ‖trace hr (hb.mul hf)‖ ≤ M * ‖trace hr hf‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow,trace_sq,trace_sq]
  exact energy_mul_le hr hb hf h

theorem trace_mul_eq (hr : 0 ≤ r) (hM : 0 ≤ M)
    (hb : AnalyticOnNhd ℂ b (closedBall 0 r)) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    (h : ∀ z : S ι, ‖b (r • z.val)‖ = M) :
    ‖trace hr (hb.mul hf)‖ = M * ‖trace hr hf‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow,trace_sq,trace_sq]
  exact energy_mul_eq h

end ANNS.ChapterIII.Hardy
