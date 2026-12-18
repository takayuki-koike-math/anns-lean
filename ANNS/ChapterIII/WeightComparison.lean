module

public import ANNS.ChapterIII.LogWeight

/-! # ANNS III.2.63. From bounded difference near the centre to all sufficiently small balls -/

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

variable {E : Type} [NormedAddCommGroup E]

def BoundedOff (φ : E → EReal) (L : E → ℝ) (good : E → Prop) : Prop :=
  ∃ C : ℝ, ∀ᶠ x in 𝓝 (0 : E), good x → ∃ t : ℝ, φ x = t ∧ |t - L x| ≤ C

variable [MeasureSpace E] [BorelSpace E]

theorem compare_small {f : E → ℂ} {φ : E → EReal} {L w : E → ℝ}
    {good : E → Prop} (hb : BoundedOff φ L good)
    (hg : ∀ᵐ v : E, good v)
    (he : ∀ v, good v → w v = Real.exp (-L v)) (hw : Measurable w)
    (hf : ∀ᶠ v in 𝓝 (0 : E), ContinuousAt f v) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (∫⁻ v in ball 0 r, density f φ v) < ⊤ ↔
      IntegrableOn (fun v ↦ ‖f v‖ ^ 2 * w v) (ball 0 r) := by
  obtain ⟨C,hc⟩ := hb
  obtain ⟨s,hs,hS⟩ := Metric.eventually_nhds_iff_ball.mp (hc.and hf)
  filter_upwards [Ioo_mem_nhdsGT hs] with r hr
  have hd : ball (0 : E) r ⊆ ball 0 s := ball_subset_ball hr.2.le
  have hc : ContinuousOn f (ball 0 r) := fun v hv ↦ (hS v (hd hv)).2.continuousWithinAt
  apply compare_log (C := C) (L := L)
  · filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem measurableSet_ball] with v hv hu
    exact ⟨he v hv,(hS v (hd hu)).1 hv⟩
  exact ((hc.norm.pow 2).aestronglyMeasurable measurableSet_ball).mul hw.aestronglyMeasurable

end ANNS.ChapterIII.WeightedIntegral
