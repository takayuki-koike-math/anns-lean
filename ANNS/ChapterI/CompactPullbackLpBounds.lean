module

public import ANNS.ChapterI.CoordinateLocalLp
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Quantitative L² control under an actual coordinate change

The constant comes from the inverse Jacobian on a compact set. No measure
bound or boundedness of the pullback operator is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped ENNReal

namespace ANNS.CoordinateMeasureChange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : OpenPartialHomeomorph E E)

theorem compact_comp_eLpNorm_bound (hψ : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source) :
    ∃ c : ℝ≥0∞,c ≠ ∞ ∧ ∀ (f : E → F),MemLp f 2 μ →
      eLpNorm (f ∘ e) 2 (μ.restrict K) ≤ c * eLpNorm f 2 μ := by
  obtain ⟨c,hc,hbound⟩ := map_restrict_compact_le μ e hψ hK hKS
  refine ⟨c ^ (1 / (2 : ℝ≥0∞)).toReal,?_,?_⟩
  · exact ENNReal.rpow_ne_top_of_nonneg (by positivity) hc
  · intro f hf
    have hm := (hf.restrict (e '' K)).of_measure_le_smul hc hbound
    rw [← eLpNorm_map_measure hm.aestronglyMeasurable
      ((e.continuousOn.mono hKS).aemeasurable hK.measurableSet)]
    apply (eLpNorm_le_of_measure_le_smul hbound).trans
    change c ^ (1 / (2 : ℝ≥0∞)).toReal * eLpNorm f 2 (μ.restrict (e '' K)) ≤ _
    exact mul_le_mul_of_nonneg_left (eLpNorm_mono_measure f Measure.restrict_le_self) (by positivity)

theorem compact_comp_lpNorm_bound (hψ : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKS : K ⊆ e.source) :
    ∃ c : ℝ,0 ≤ c ∧ ∀ (f : E → F),MemLp f 2 μ →
      lpNorm (f ∘ e) 2 (μ.restrict K) ≤ c * lpNorm f 2 μ := by
  obtain ⟨c,hc,hbound⟩ := compact_comp_eLpNorm_bound (F := F) μ e hψ hK hKS
  refine ⟨c.toReal,ENNReal.toReal_nonneg,?_⟩
  intro f hf
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top hc hf.eLpNorm_ne_top) (hbound f hf)
  simpa only [ENNReal.toReal_mul,toReal_eLpNorm] using h

end ANNS.CoordinateMeasureChange
