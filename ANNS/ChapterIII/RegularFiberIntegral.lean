module

public import ANNS.ChapterIII.RegularFiberSeries

/-! # ANNS III.2.99. Interchanging integration, summation on a fiber and the partition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
open Set Function Filter MeasureTheory Slicing
open scoped Topology
variable {X Y ι : Type} [MeasurableSpace Y] {μ : Measure Y}

theorem integral_fiber_norm {G : Y → X → ℂ} {g h : Y → ℂ} {b : ℝ}
    (hg : Integrable g μ) (hh : Integrable h μ)
    (ha : ∀ᵐ y ∂μ, HasSum (G y) (g y))
    (hc : ∀ᵐ y ∂μ, HasSum (fun x => (‖G y x‖ : ℂ)) (h y)) (he : (∫ z, h z ∂μ) = b) :
    (∫ y, ‖g y‖ ∂μ) ≤ b ∧ (∫ y, ‖h y‖ ∂μ) = b := by
  have hr : (∫ y, (h y).re ∂μ) = b := (integral_re hh).trans (congrArg Complex.re he)
  constructor
  · apply le_trans _ hr.le
    apply integral_mono_ae hg.norm hh.re
    filter_upwards [ha,hc] with y hy hz using (fiber_norm hy hz).1
  · apply Eq.trans _ hr
    apply integral_congr_ae
    filter_upwards [ha,hc] with y hy hz using (fiber_norm hy hz).2.1

theorem fiber_integral [Countable ι] {G : ι → Y → X → ℂ} {a : ι → ℂ} {b : ι → ℝ} {t : ℂ}
    (ha : ∀ i, SumIntegral μ (G i) (a i))
    (hb : ∀ i, SumIntegral μ (fun y x => (‖G i y x‖ : ℂ)) (b i))
    (hs : HasSum a t) (ht : Summable b) :
    SumIntegral μ (fun y x => ∑' i, G i y x) t := by
  choose g hg hga hge using ha
  choose h hh hha hhe using hb
  have hn (i) := integral_fiber_norm (hg i) (hh i) (hga i) (hha i) (hhe i)
  have hgs : Summable fun i => ∫ z, ‖g i z‖ ∂μ := by
    apply ht.of_norm_bounded
    intro i
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hn i).1
  have hhs : Summable fun i => ∫ z, ‖h i z‖ ∂μ := ht.congr (fun i => (hn i).2.symm)
  refine ⟨_,(series_integrable hg hgs).1,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr hga,ae_all_iff.mpr hha,(series_integrable hh hhs).2]
      with y hy hy' ht
    exact fiber_interchange (G := fun i => G i y) hy hy' ht
  rw [← integral_tsum_of_summable_integral_norm hg hgs]
  exact (tsum_congr hge).trans hs.tsum_eq

end ANNS.ChapterIII.RegularIntegration
