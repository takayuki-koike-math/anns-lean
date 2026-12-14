module

public import ANNS.ChapterI.L2Averages
public import ANNS.ChapterI.IntegrableAverages
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Actual L2 averaging on noncompact groups

The norm-preserving translation orbit is integrable against every finite
kernel measure. Concentration implies strong convergence without requiring
the underlying group to be compact. Closed invariant graphs are preserved.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory

namespace ANNS.L2Translations

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [μ.IsAddLeftInvariant] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop]

theorem shift_integrable_finite (ν : Measure G) [IsFiniteMeasure ν] (u : Lp ℂ 2 μ) :
    Integrable (fun t ↦ shift μ t u) ν :=
  (integrable_const ‖u‖).mono' (shift_continuous μ u).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun t ↦ (shift_norm μ t u).le))

def meanLM (ν : Measure G) [IsFiniteMeasure ν] : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun := average μ ν
  map_add' u v := by
    simp only [average,map_add,integral_add (shift_integrable_finite μ ν u) (shift_integrable_finite μ ν v)]
  map_smul' c u := by
    simp only [average,map_smul,integral_smul,RingHom.id_apply]

def mean (ν : Measure G) [IsProbabilityMeasure ν] : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (meanLM μ ν).mkContinuous 1 (fun u ↦ by
    change ‖average μ ν u‖ ≤ 1*‖u‖
    rw [one_mul]
    exact average_norm_le μ ν u)

theorem mean_apply (ν : Measure G) [IsProbabilityMeasure ν] (u : Lp ℂ 2 μ) :
    mean μ ν u=∫ t,shift μ t u ∂ν := rfl

theorem mean_norm_le (ν : Measure G) [IsProbabilityMeasure ν] (u : Lp ℂ 2 μ) :
    ‖mean μ ν u‖ ≤ ‖u‖ := average_norm_le μ ν u

theorem mean_tendsto {ι : Type*} (ν : ι → Measure G) [∀ i,IsProbabilityMeasure (ν i)]
    (l : Filter ι) (hc : ConcentratingAverages.ConcentratesAt ν l 0) (u : Lp ℂ 2 μ) :
    Tendsto (fun i ↦ mean μ (ν i) u) l (𝓝 u) := by
  have h := ConcentratingAverages.tendsto_average_of_integrable ν l 0 hc
    (fun t ↦ shift μ t u) (shift_continuous μ u).continuousAt (fun i ↦ shift_integrable_finite μ (ν i) u)
  rwa [shift_zero] at h

theorem mean_mem_closed_relation
    (S : Submodule ℂ (Lp ℂ 2 μ × Lp ℂ 2 μ))
    (hc : IsClosed (S : Set (Lp ℂ 2 μ × Lp ℂ 2 μ)))
    (ht : ∀ t u v,(u,v) ∈ S → (shift μ t u,shift μ t v) ∈ S)
    (ν : Measure G) [IsProbabilityMeasure ν] {u v : Lp ℂ 2 μ} (h : (u,v) ∈ S) :
    (mean μ ν u,mean μ ν v) ∈ S := by
  have hi := (shift_integrable_finite μ ν u).prodMk (shift_integrable_finite μ ν v)
  have hm := (S.restrictScalars ℝ).convex.integral_mem hc
    (Filter.Eventually.of_forall (fun t ↦ ht t u v h)) hi
  have he : (∫ t,(shift μ t u,shift μ t v) ∂ν)=(mean μ ν u,mean μ ν v) := by
    apply Prod.ext
    · exact ((ContinuousLinearMap.fst ℂ _ _).integral_comp_comm hi).symm
    · exact ((ContinuousLinearMap.snd ℂ _ _).integral_comp_comm hi).symm
  rwa [he] at hm

end ANNS.L2Translations
