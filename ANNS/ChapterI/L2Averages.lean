module

public import ANNS.ChapterI.L2Translations
public import ANNS.ChapterI.ConcentratingAverages

/-! # Appendix I.8.38: L² convergence of normalized translation averages

The averaging map is a continuous linear contraction on actual L² classes.
Probability kernels concentrating at the identity converge strongly to the
identity. This proves the norm estimate behind the Appendix argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.L2Translations

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Measure G) [μ.IsAddLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

def average (ν : Measure G) (u : Lp ℂ 2 μ) : Lp ℂ 2 μ := ∫ t,shift μ t u ∂ν

theorem shift_integrable (ν : Measure G) [IsFiniteMeasure ν] (u : Lp ℂ 2 μ) :
    Integrable (fun t ↦ shift μ t u) ν :=
  (shift_continuous μ u).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

omit [CompactSpace G] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
theorem average_norm_le (ν : Measure G) [IsProbabilityMeasure ν] (u : Lp ℂ 2 μ) :
    ‖average μ ν u‖ ≤ ‖u‖ := by
  have h := norm_integral_le_of_norm_le_const (μ := ν)
    (Filter.Eventually.of_forall (fun t ↦ (shift_norm μ t u).le))
  simpa [Measure.real,average] using h

def averageLM (ν : Measure G) [IsFiniteMeasure ν] : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := average μ ν
  map_add' u v := by
    simp only [average,map_add,integral_add (shift_integrable μ ν u) (shift_integrable μ ν v)]
  map_smul' c u := by
    simp only [average,map_smul,integral_smul,RingHom.id_apply]

def averageCLM (ν : Measure G) [IsProbabilityMeasure ν] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (averageLM μ ν).mkContinuous 1 (fun u ↦ by
    change ‖average μ ν u‖ ≤ 1*‖u‖
    rw [one_mul]
    exact average_norm_le μ ν u)

theorem averageCLM_apply (ν : Measure G) [IsProbabilityMeasure ν] (u : Lp ℂ 2 μ) :
    averageCLM μ ν u=average μ ν u := rfl

theorem average_tendsto {ι : Type*} (ν : ι → Measure G) [∀ i,IsProbabilityMeasure (ν i)]
    (l : Filter ι) (hc : ConcentratingAverages.ConcentratesAt ν l 0) (u : Lp ℂ 2 μ) :
    Tendsto (fun i ↦ averageCLM μ (ν i) u) l (𝓝 u) := by
  have h := ConcentratingAverages.tendsto_average ν l 0 hc (fun t ↦ shift μ t u) (shift_continuous μ u)
  rwa [shift_zero] at h

end ANNS.L2Translations
