module

public import ANNS.ChapterI.CoordinateMeasureChange

/-! # Local Lp is invariant under C1 coordinate diffeomorphisms

The bound for the image measure on each compact is obtained from the actual
inverse Jacobian. No bound, measure-class preservation, or Lp preservation is
an external hypothesis. The result includes p = infinity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped ENNReal

namespace ANNS.CoordinateMeasureChange

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (e : OpenPartialHomeomorph E E)

theorem map_restrict_compact_le (hψ : ContDiffOn ℝ 1 e.symm e.target)
    {K : Set E} (hK : IsCompact K) (hKU : K ⊆ e.source) :
    ∃ c : ℝ≥0∞,c ≠ ∞ ∧ (μ.restrict K).map e ≤ c • μ.restrict (e '' K) := by
  have hTV : e '' K ⊆ e.target := image_subset_iff.mpr (fun _ hx ↦ e.map_source (hKU hx))
  have hT := hK.image_of_continuousOn (e.continuousOn.mono hKU)
  have hc : ContinuousOn (inverseJacobian e) e.target :=
    (ContinuousLinearMap.continuous_det.comp_continuousOn
      (hψ.continuousOn_fderiv_of_isOpen e.open_target le_rfl)).abs
  obtain ⟨c,hc⟩ := hT.exists_bound_of_continuousOn (hc.mono hTV)
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal_ne_top,?_⟩
  rw [map_restrict_eq_density μ e (hψ.differentiableOn one_ne_zero) hK.measurableSet hKU,
    ← MeasureTheory.withDensity_const]
  apply withDensity_mono
  filter_upwards [ae_restrict_mem hT.measurableSet] with x hx
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hc x hx))

/-- Pullback preserves local Lp when the inverse coordinate change is C1. -/
theorem localLp_comp {f : E → F} {p : ℝ≥0∞}
    (hψ : ContDiffOn ℝ 1 e.symm e.target) (hf : LocalLp.On f p μ e.target) :
    LocalLp.On (f ∘ e) p μ e.source := by
  apply (LocalLp.on_iff_compact e.open_source).mpr
  intro K hKU hK
  have hT := hK.image_of_continuousOn (e.continuousOn.mono hKU)
  have hTV : e '' K ⊆ e.target := image_subset_iff.mpr (fun _ hx ↦ e.map_source (hKU hx))
  obtain ⟨c,hc,hbound⟩ := map_restrict_compact_le μ e hψ hK hKU
  exact ((hf.memLp_compact hTV hT).of_measure_le_smul hc hbound).comp_of_map
    ((e.continuousOn.mono hKU).aemeasurable hK.measurableSet)

/-- I.8.15: local Lp is independent of smooth base coordinates. -/
theorem localLp_comp_iff {f : E → F} {p : ℝ≥0∞}
    (hφ : ContDiffOn ℝ 1 e e.source) (hψ : ContDiffOn ℝ 1 e.symm e.target) :
    LocalLp.On (f ∘ e) p μ e.source ↔ LocalLp.On f p μ e.target := by
  refine ⟨fun h ↦ ?_,localLp_comp μ e hψ⟩
  have hh := localLp_comp μ e.symm hφ h
  apply hh.congr
  filter_upwards [ae_restrict_mem e.open_target.measurableSet] with x hx
  simp only [Function.comp_apply,e.right_inv hx]

end ANNS.CoordinateMeasureChange
