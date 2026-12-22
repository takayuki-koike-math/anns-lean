module

public import ANNS.ChapterIII.MultiplierSheaf

/-! # ANNS III.2.133. A weight identically minus infinity kills the germ -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {φ ψ : X → EReal} {f g : X → ℂ} {x : X} {U V : Opens X}

open Atlas
variable [μ.IsOpenPosMeasure]

theorem Near.eq_zero (h : Near μ φ f x) (he : ∀ᶠ y in 𝓝 x, φ y = ⊥)
    (hf : ContinuousAt f x) : f x = 0 := by
  by_contra hn
  obtain ⟨U,hx,hu⟩ := h
  obtain ⟨s,hs,ho,hy⟩ := mem_nhds_iff.mp
    (he.and ((hf.eventually_ne hn).and (U.isOpen.mem_nhds hx)))
  have htop : (∫⁻ _ in s, (⊤ : ℝ≥0∞) ∂μ) < ⊤ := by
    have hm := lt_of_le_of_lt
      (lintegral_mono_set (show s ⊆ U from fun _ hz ↦ (hs hz).2.2)) hu
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) hm
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hz
    obtain ⟨hp,hn',_⟩ := hs hz
    have hq := ENNReal.ofReal_pos.mpr (pow_pos (norm_pos_iff.mpr hn') 2)
    rw [density,hp,EReal.neg_bot,EReal.exp_top,ENNReal.mul_top hq.ne']
  rw [lintegral_const,Measure.restrict_apply_univ,ENNReal.top_mul
    (ho.measure_pos μ ⟨x,hy⟩).ne'] at htop
  exact lt_irrefl _ htop

theorem zero_germ (h : Near μ φ f x) (he : ∀ᶠ y in 𝓝 x, φ y = ⊥)
    (hf : ∀ᶠ y in 𝓝 x, ContinuousAt f y) : f =ᶠ[𝓝 x] 0 := by
  filter_upwards [h.eventually,eventually_eventually_nhds.mpr he,hf] with y hy ht hc
  exact hy.eq_zero ht hc

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
