module

public import ANNS.ChapterI.CoordinateAEEquiv
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-! # The local Lp coordinate theorem applied to actual manifold charts -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory IsManifold
open scoped ContDiff Manifold ENNReal

namespace ANNS.SmoothChartLocalLp

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (a b : OpenPartialHomeomorph M E)
    (ha : a ∈ maximalAtlas 𝓘(ℝ,E) ∞ M) (hb : b ∈ maximalAtlas 𝓘(ℝ,E) ∞ M)

include ha hb

theorem transition_smooth : ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source :=
  contMDiffOn_iff_contDiffOn.mp
    (contMDiffOn_of_mem_contDiffGroupoid (compatible_of_mem_maximalAtlas ha hb))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- The coordinate theorem uses maximal-atlas membership, not an assumed measure transformation. -/
theorem localLp_transition_iff {F : Type*} [NormedAddCommGroup F] (f : E → F) (p : ℝ≥0∞) :
    LocalLp.On (f ∘ (a.symm.trans b)) p μ (a.symm.trans b).source ↔
      LocalLp.On f p μ (a.symm.trans b).target := by
  apply CoordinateMeasureChange.localLp_comp_iff μ (a.symm.trans b)
  · exact (transition_smooth a b ha hb).of_le (by simp)
  · change ContDiffOn ℝ 1 (a.symm.trans b).symm (a.symm.trans b).symm.source
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,OpenPartialHomeomorph.symm_symm]
    exact (transition_smooth b a hb ha).of_le (by simp)

end ANNS.SmoothChartLocalLp
