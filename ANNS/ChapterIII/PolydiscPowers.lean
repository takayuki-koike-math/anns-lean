module

public import ANNS.ChapterIII.PowerBall
public import Mathlib.MeasureTheory.Integral.Pi

/-! # ANNS III.2.63. Product powers on a polydisc and one-coordinate lower tests -/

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

variable {z : ι → ℂ} {γ : ι → ℝ} {φ : (ι → ℂ) → EReal} {u : (ι → ℂ) → ℂ}

def offPlanes (v : ι → ℂ) : Prop := ∀ j, v j ≠ 0

theorem ae_offPlanes : ∀ᵐ v : ι → ℂ, offPlanes v := by
  rw [volume_pi]
  exact ae_all_iff.mpr fun j ↦ Measure.ae_eval_ne _ j 0

theorem polydisc (hr : 0 < r) :
    ball (0 : ι → ℂ) r = univ.pi fun _ ↦ ball (0 : ℂ) r := ball_pi _ hr

theorem integrable_product (hr : 0 < r) (hγ : ∀ j, -2 < γ j) :
    IntegrableOn (fun v : ι → ℂ ↦ ∏ j, ‖v j‖ ^ γ j) (ball 0 r) := by
  rw [IntegrableOn,volume_pi,polydisc hr,Measure.restrict_pi_pi]
  exact Integrable.fintype_prod (f := fun i (w : ℂ) ↦ ‖w‖ ^ γ i)
    (fun i ↦ (complex_power hr _).mpr (hγ i))

theorem single_power (j : ι) (hz : z j = 0) (hr : 0 < r)
    (hi : IntegrableOn (fun v : ι → ℂ ↦ ‖v j‖ ^ a) (ball z r)) : -2 < a := by
  let m (i : ι) := (volume : Measure ℂ).restrict (ball (z i) r)
  let w : ℂ → ℝ := fun y ↦ ‖y‖ ^ a
  let c := ∏ i ∈ Finset.univ.erase j, m i univ
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ ↦ by
    rw [show m i univ = _ from Measure.restrict_apply_univ _]
    exact (measure_ball_pos volume (z i) hr).ne')
  have ht : c ≠ ⊤ := ENNReal.prod_ne_top (fun i _ ↦ by
    rw [show m i univ = _ from Measure.restrict_apply_univ _]
    exact measure_ball_lt_top.ne)
  have hw : Integrable w ((Measure.pi m).map (Function.eval j)) := by
    apply (integrable_map_measure (μ := Measure.pi m) (f := (Function.eval j : (ι → ℂ) → ℂ))
      (g := w) (show Measurable w from measurable_norm.pow_const a).aestronglyMeasurable
      (show Measurable (Function.eval j : (ι → ℂ) → ℂ) from measurable_pi_apply j).aemeasurable).mpr
    rw [IntegrableOn,ball_pi _ hr,volume_pi,Measure.restrict_pi_pi] at hi
    exact hi
  rw [Measure.pi_map_eval,integrable_smul_measure hc ht] at hw
  apply (complex_power hr a).mp
  change Integrable w (volume.restrict (ball (0 : ℂ) r))
  rw [← hz]
  exact hw

end ANNS.ChapterIII.WeightedIntegral
