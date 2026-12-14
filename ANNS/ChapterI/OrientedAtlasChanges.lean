module

public import ANNS.ChapterI.OrientedAtlasIntegration

/-! # The constructed global integral is invariant under an oriented change of atlas -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory TopologicalSpace
open scoped ContDiff Manifold

namespace ANNS.OrientedAtlasIntegral

variable {E M A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SigmaCompactSpace M]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem integral_change_cover
    (c : A → OpenPartialHomeomorph M E) (d : B → OpenPartialHomeomorph M E)
    (C : OrientedCover c) (D : OrientedCover d) (K : Compacts M)
    (f : A → E → ℂ) (g : B → E → ℂ)
    (hf : ∀ i,LocallyIntegrableOn (f i) (c i).target μ)
    (hg : ∀ j,LocallyIntegrableOn (g j) (d j).target μ)
    (hfK : Supported c K f) (hgK : Supported d K g)
    (hpos : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      0 < (fderiv ℝ ((c i).symm.trans (d j)) y).det)
    (hfg : ∀ i j y,y ∈ ((c i).symm.trans (d j)).source →
      f i y=(fderiv ℝ ((c i).symm.trans (d j)) y).det •
        g j ((c i).symm.trans (d j) y)) :
    integral c μ C K f=integral d μ D K g := by
  let P := compactPartition c C K
  let Q := compactPartition d D K
  apply finiteIntegral_independent_of_locallyIntegrable μ
    (fun i ↦ c (P.chart i)) (fun j ↦ d (Q.chart j))
    (fun i ↦ f (P.chart i)) (fun j ↦ g (Q.chart j)) K
    (fun i ↦ P.weight i) (fun j ↦ Q.weight j)
    (fun i ↦ (P.weight i).property.continuous) (fun j ↦ (Q.weight j).property.continuous)
    P.compact Q.compact P.subordinate Q.subordinate P.sum_eq_one Q.sum_eq_one
    (fun i ↦ hfK (P.chart i)) (fun j ↦ hgK (Q.chart j))
    (fun i ↦ hf (P.chart i)) (fun j ↦ hg (Q.chart j))
  · intro i j
    exact (SmoothChartLocalLp.transition_smooth _ _ (C.smooth _) (D.smooth _)).differentiableOn (by simp)
  · exact fun i j ↦ hpos (P.chart i) (Q.chart j)
  · exact fun i j ↦ hfg (P.chart i) (Q.chart j)

end ANNS.OrientedAtlasIntegral
