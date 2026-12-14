module

public import ANNS.ChapterI.SubharmonicBasic

/-! # Compact upper bounds and circle integrability of the lower truncations
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Metric
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z : ℂ} {r b : ℝ}

theorem bounded_on {K : Set ℂ} (hK : IsCompact K) (hu : UpperSemicontinuousOn u K) :
    ∃ M : ℝ,∀ z ∈ K,u z ≤ M := by
  obtain ⟨M,hM⟩ := (upper_clip hu 0).bddAbove_of_isCompact hK
  exact ⟨M,fun z hz ↦ (le_clip 0 _ z).trans (WithBot.coe_le_coe.mpr
    (hM (mem_image_of_mem _ hz)))⟩

theorem abs_bound {a M t : ℝ} (ha : a ≤ t) (hM : t ≤ M) : ‖t‖ ≤ |a| + |M| := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨by linarith [neg_abs_le a,abs_nonneg M],by linarith [le_abs_self M,abs_nonneg a]⟩

theorem circle_integrable (hv : UpperSemicontinuousOn v (sphere c |r|))
    (hb : ∀ z ∈ sphere c |r|, b ≤ v z) : CircleIntegrable v c r := by
  have h : UpperSemicontinuous (v ∘ circleMap c r) := upperSemicontinuousOn_univ_iff.mp
    (hv.comp (continuous_circleMap c r).continuousOn (fun t _ ↦ circleMap_mem_sphere' c r t))
  obtain ⟨M,hM⟩ := hv.bddAbove_of_isCompact (isCompact_sphere c |r|)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity : 0 ≤ 2 * π)).mpr
  refine IntegrableOn.of_bound (measure_Ioc_lt_top) h.measurable.aestronglyMeasurable
    (|b|+|M|) (Eventually.of_forall fun t ↦ ?_)
  exact abs_bound (hb _ (circleMap_mem_sphere' c r t))
    (hM (mem_image_of_mem _ (circleMap_mem_sphere' c r t)))

theorem clip_integrable (hu : UpperSemicontinuousOn u U) (hr : 0 ≤ r)
    (h : sphere c r ⊆ U) (b : ℝ) : CircleIntegrable (clip b u) c r := by
  exact circle_integrable (b := b)
    ((upper_clip hu b).mono (by rwa [abs_of_nonneg hr])) (fun _ _ ↦ floor_le _ _ _)

theorem floor_average (h : CircleIntegrable (clip b u) c r) :
    b ≤ circleAverage (clip b u) c r := by
  simpa only [circleAverage_const] using
    circleAverage_mono (circleIntegrable_const b c r) h (fun _ _ ↦ floor_le _ _ _)

theorem SubharmonicOn.clip_mean (hu : SubharmonicOn u U) (hc : U ∈ 𝓝 c) (b : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), clip b u c ≤ circleAverage (clip b u) c r := by
  filter_upwards [hu.mean c (mem_of_mem_nhds hc),small_discs hc] with r he h
  exact clip_le_iff.mpr ⟨floor_average (clip_integrable hu.upper h.1.le
    (sphere_subset_closedBall.trans h.2) b),he b⟩

end ANNS.OneVariable
