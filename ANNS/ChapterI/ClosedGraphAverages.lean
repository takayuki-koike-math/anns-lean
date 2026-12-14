module

public import ANNS.ChapterI.L2Averages
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Appendix I.8.38: averaging preserves closed translation-invariant graphs

This is a general closed-subspace lemma. The following circle module proves
its translation-invariance premise for actual weak derivatives of every order.
-/

@[expose] public section
noncomputable section
open Set Function Filter Topology MeasureTheory

namespace ANNS.L2Translations

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [μ.IsAddLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

theorem average_mem_closed_relation
    (S : Submodule ℂ (Lp ℂ 2 μ × Lp ℂ 2 μ))
    (hc : IsClosed (S : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)))
    (ht : ∀ t u v,(u,v) ∈ S → (shift μ t u,shift μ t v) ∈ S)
    (ν : Measure G) [IsProbabilityMeasure ν] {u v : Lp ℂ 2 μ} (h : (u,v) ∈ S) :
    (averageCLM μ ν u,averageCLM μ ν v) ∈ S := by
  have hi := (shift_integrable μ ν u).prodMk (shift_integrable μ ν v)
  have hm := (S.restrictScalars ℝ).convex.integral_mem hc
    (Filter.Eventually.of_forall (fun t ↦ ht t u v h)) hi
  have he : (∫ t,(shift μ t u,shift μ t v) ∂ν)=(averageCLM μ ν u,averageCLM μ ν v) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℂ _ _).integral_comp_comm hi).symm
    · exact ((ContinuousLinearMap.snd ℂ _ _).integral_comp_comm hi).symm
  rwa [he] at hm

end ANNS.L2Translations
