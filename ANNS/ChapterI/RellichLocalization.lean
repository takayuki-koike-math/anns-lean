module

public import ANNS.ChapterI.RellichMollification

/-! # Local L² control by mollification tests on a compact carrier

Only the input needs the given support. Restricting the mollification
back to the same compact set can only decrease its approximation error.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff

namespace ANNS.CompactSobolev
open EuclideanMollifiers ConcreteMollifiers PointwiseMollifiers L2Translations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem restrict_norm (K : Set E) (hK : MeasurableSet K) (hf : μ K ≠ ⊤)
    (u v : Lp ℂ 2 μ) (hu : ∀ᵐ x ∂μ,x ∉ K → u x = 0)
    {δ : ℝ} (hδ : 0 ≤ δ) (hv : ∀ᵐ x ∂μ,x ∈ K → ‖v x‖ ≤ δ) :
    ‖u‖ ≤ ‖v-u‖ + δ * ‖indicatorConstLp 2 hK hf (1 : ℂ)‖ := by
  let a := indicatorConstLp 2 hK hf (1 : ℂ)
  have hw := MemLp.indicator hK.nullMeasurableSet (Lp.memLp v)
  let w := hw.toLp _
  have he : w =ᵐ[μ] K.indicator v := hw.coeFn_toLp
  have h₁ : ‖w-u‖ ≤ ‖v-u‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_sub w u,Lp.coeFn_sub v u,he,hu] with x hx hy hz ht
    rw [hx,hy,Pi.sub_apply,Pi.sub_apply,hz]
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · simp [indicator_of_notMem h,ht h]
  have h₂ : ‖w‖ ≤ ‖δ • a‖ := by
    apply Lp.norm_le_norm_of_ae_le
    have ha : a =ᵐ[μ] K.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    filter_upwards [Lp.coeFn_smul δ a,he,hv,ha] with x hx hy hz ht
    rw [hx,hy,Pi.smul_apply,ht]
    by_cases h : x ∈ K
    · simpa [indicator_of_mem h,norm_smul,Real.norm_of_nonneg hδ] using hz h
    · simp [indicator_of_notMem h]
  rw [norm_smul,Real.norm_of_nonneg hδ] at h₂
  calc
    _ = ‖w-(w-u)‖ := by rw [sub_sub_cancel]
    _ ≤ ‖w‖ + ‖w-u‖ := norm_sub_le _ _
    _ ≤ _ := by rw [add_comm]; exact add_le_add h₁ h₂

theorem norm_of_tests {K : Set E} (hK : IsCompact K) (u : Lp ℂ 2 μ)
    (hu : ∀ᵐ x ∂μ,x ∉ K → u x = 0) {C : ℝ} (hC : 0 ≤ C)
    (ht : ∀ v, ‖shift μ v u - u‖ ≤ C * ‖v‖)
    (k : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hh : ∀ x ∈ K, ‖inner ℂ (mollifierTest μ k x) u‖ ≤ δ) :
    ‖u‖ ≤ C * radius k + δ * ‖indicatorConstLp 2 hK.measurableSet
      (hK.measure_lt_top (μ := μ)).ne (1 : ℂ)‖ := by
  have he : u =ᵐ[μ] K.indicator u := by
    filter_upwards [hu] with x hx
    by_cases h : x ∈ K
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h,hx h]
  have hm := mollify_ae_inner μ k u he
    (HasCompactSupport.of_support_subset_isCompact hK support_indicator_subset)
  refine le_trans (restrict_norm μ K hK.measurableSet hK.measure_lt_top.ne u
    (mollify μ (kernel E μ k) u) hu hδ ?_) (add_le_add_left ?_ _)
  · filter_upwards [hm] with x hx hxK
    rw [hx]
    exact hh x hxK
  · exact mollify_error μ u hC ht k

end ANNS.CompactSobolev
