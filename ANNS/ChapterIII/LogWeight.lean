module

public import ANNS.ChapterIII.PowerBall
public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp

/-! # ANNS III.2.63. Bounded perturbations of a logarithmic weight off a negligible set -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.WeightedIntegral

open Filter Set Metric MeasureTheory Hardy
open scoped Topology Classical ENat NNReal ENNReal

variable {ι : Type} [Fintype ι] {f g : W ι → ℂ} {r s C a b : ℝ} {k n : ℕ}

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {F G : X → ℝ≥0∞}

/-- The extended nonnegative integral is meaningful even on a polar set
where the potential takes the value minus infinity. -/
def density (f : X → ℂ) (φ : X → EReal) (x : X) : ℝ≥0∞ :=
  ENNReal.ofReal (‖f x‖ ^ 2) * EReal.exp (-φ x)

theorem finite_domination (h : (∫⁻ x, G x ∂μ) < ⊤)
    (he : ∀ᵐ x ∂μ, F x ≤ ENNReal.ofReal C * G x) :
    (∫⁻ x, F x ∂μ) < ⊤ := by
  apply lt_of_le_of_lt (lintegral_mono_ae he)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h

theorem exp_bound (t : ℝ) (ht : 0 ≤ t) (h : b - a ≤ C) :
    ENNReal.ofReal t * ENNReal.ofReal (Real.exp (-a)) ≤
      ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (t * Real.exp (-b)) := by
  rw [← ENNReal.ofReal_mul ht,← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm,
    ← Real.exp_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) ht)

theorem compare_log {f : X → ℂ} {φ : X → EReal} {L w : X → ℝ}
    (he : ∀ᵐ x ∂μ, w x = Real.exp (-L x) ∧
      ∃ t : ℝ, φ x = t ∧ |t - L x| ≤ C)
    (hm : AEStronglyMeasurable (fun x ↦ ‖f x‖ ^ 2 * w x) μ) :
    (∫⁻ x, density f φ x ∂μ) < ⊤ ↔ Integrable (fun x ↦ ‖f x‖ ^ 2 * w x) μ := by
  have hp : 0 ≤ᵐ[μ] (fun x ↦ ‖f x‖ ^ 2 * w x) := by
    filter_upwards [he] with x hx
    change 0 ≤ ‖f x‖ ^ 2 * w x
    rw [hx.1];positivity
  rw [Integrable, and_iff_right hm,hasFiniteIntegral_iff_ofReal hp]
  constructor
  · intro h
    refine finite_domination (C := Real.exp C) h ?_
    filter_upwards [he] with x hx
    obtain ⟨hw,t,ht,hl⟩ := hx
    dsimp only [density]
    rw [ht,← EReal.coe_neg,EReal.exp_coe,hw,ENNReal.ofReal_mul (sq_nonneg ‖f x‖)]
    simpa only [ENNReal.ofReal_mul (sq_nonneg ‖f x‖)] using
      exp_bound _ (sq_nonneg ‖f x‖) (abs_le.mp hl).2
  intro h
  refine finite_domination (C := Real.exp C) h ?_
  filter_upwards [he] with x hx
  obtain ⟨hw,t,ht,hl⟩ := hx
  dsimp only [density]
  rw [ht,← EReal.coe_neg,EReal.exp_coe,hw]
  exact exp_bound _ (sq_nonneg ‖f x‖) (by linarith [(abs_le.mp hl).1])

end ANNS.ChapterIII.WeightedIntegral
