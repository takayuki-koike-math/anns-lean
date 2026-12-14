module

public import ANNS.ChapterI.ClosedGraphAverages
public import ANNS.ChapterI.CircleTranslations

/-! # Appendix I.8.38(ii): averaging commutes with circle weak derivatives

Every probability average preserves the actual maximal weak derivative graph.
Concentration at zero gives simultaneous L² convergence of a function and its
weak derivative. The higher-dimensional d-bar and pointwise smooth convolution
identifications are not asserted by this circle result.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem weakCircleDerivative_average {m : ℕ} {u v : CircleL2}
    (h : HasWeakCircleDerivative m u v) (ν : Measure (AddCircle (2*Real.pi)))
    [IsProbabilityMeasure ν] :
    HasWeakCircleDerivative m (L2Translations.averageCLM AddCircle.haarAddCircle ν u)
      (L2Translations.averageCLM AddCircle.haarAddCircle ν v) := by
  rw [← circleDerivative_graph] at h ⊢
  apply L2Translations.average_mem_closed_relation AddCircle.haarAddCircle
    (circleDerivative m).graph (circleDerivative_closed m) _ ν h
  intro t a b hab
  rw [circleDerivative_graph] at hab ⊢
  exact weakCircleDerivative_shift hab t

theorem weakCircleDerivative_average_tendsto {ι : Type*}
    (ν : ι → Measure (AddCircle (2*Real.pi))) [∀ i,IsProbabilityMeasure (ν i)]
    (l : Filter ι) (hc : ConcentratingAverages.ConcentratesAt ν l 0)
    {m : ℕ} {u v : CircleL2} (h : HasWeakCircleDerivative m u v) :
    (∀ i,HasWeakCircleDerivative m (L2Translations.averageCLM AddCircle.haarAddCircle (ν i) u)
      (L2Translations.averageCLM AddCircle.haarAddCircle (ν i) v)) ∧
    Tendsto (fun i ↦ (L2Translations.averageCLM AddCircle.haarAddCircle (ν i) u,
      L2Translations.averageCLM AddCircle.haarAddCircle (ν i) v)) l (𝓝 (u,v)) := by
  exact ⟨fun i ↦ weakCircleDerivative_average h (ν i),
    (L2Translations.average_tendsto _ ν l hc u).prodMk_nhds
      (L2Translations.average_tendsto _ ν l hc v)⟩

end ANNS.CircleSobolev
