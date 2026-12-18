module

public import ANNS.ChapterIII.RadialCriterionL2
public import ANNS.ChapterIII.WeightComparison

/-! # ANNS III.2.63. The ball criterion for a bounded perturbation of the radial logarithmic weight -/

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

open Oka.HolGerm Oka.Grauert.Cut VanishingOrder

def ballLog (a : ℝ) (z : W ι) := a * Real.log (∑ j, ‖z j‖ ^ 2)

theorem exp_ballLog {z : W ι} (hz : z ≠ 0) (a : ℝ) :
    ‖z‖ ^ (-2*a) = Real.exp (-ballLog a z) := by
  rw [ballLog,← EuclideanSpace.norm_sq_eq,Real.log_pow,Real.rpow_def_of_pos (norm_pos_iff.mpr hz)]
  congr 1
  push_cast
  ring

open scoped Weierstrass
variable [Nonempty ι]

/-- Appendix p. 901, second criterion. Values of the potential at zero do not affect
the answer. The extended integral comparison does not require extra regularity of ψ. -/
theorem mini_exercise_2_63_ii {ψ : W ι → EReal} (ha : 0 ≤ a)
    (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density f ψ v) < ⊤ ↔
      ofFun f hf ∈ maximal (W ι) ^ (⌊a⌋₊ + 1 - Fintype.card ι) := by
  have h := compare_small (w := fun v ↦ ‖v‖ ^ (-2*a)) hb (by simp [ae_iff])
    (fun _ hv ↦ exp_ballLog hv a) (measurable_norm.pow_const _)
    (hf.eventually_analyticAt.mono fun _ hz ↦ hz.continuousAt)
  filter_upwards [h,radial_small ha hf] with r hr he
  exact hr.trans he

theorem ball_point_order {ψ : W ι → EReal} (ha : 0 ≤ a)
    (hb : BoundedOff ψ (ballLog a) (fun v ↦ v ≠ 0)) (hf : AnalyticAt ℂ f 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density f ψ v) < ⊤ ↔
      ↑(threshold a (Fintype.card ι)) ≤ pointOrder (ofFun f hf) := by
  filter_upwards [mini_exercise_2_63_ii ha hb hf] with r hr
  rw [maximal_power]
  exact hr

end ANNS.ChapterIII.WeightedIntegral
