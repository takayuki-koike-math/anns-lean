module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Tactic

/-! # Norm convergence of concentrated probability averages

This is the Banach-valued estimate used in Appendix I.8.38 after proving
strong continuity of L² translations. The support-concentration and mass-one
properties are hypotheses on the averaging kernels, not a convergence input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.ConcentratingAverages

variable {X ι : Type*} [TopologicalSpace X] [MeasurableSpace X]

def ConcentratesAt (ν : ι → Measure X) (l : Filter ι) (x : X) : Prop :=
  ∀ U ∈ 𝓝 x,∀ᶠ i in l,∀ᵐ t ∂ν i,t ∈ U

variable [BorelSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem average_sub_norm_le (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → E) (hF : Continuous F) (x : X) {ε : ℝ}
    (hε : ∀ᵐ t ∂ν,‖F t-F x‖ ≤ ε) : ‖(∫ t,F t ∂ν)-F x‖ ≤ ε := by
  have hi : Integrable F ν := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have he : (∫ t,F t ∂ν)-F x=∫ t,F t-F x ∂ν := by
    rw [integral_sub hi (integrable_const _)]
    simp
  rw [he]
  simpa using norm_integral_le_of_norm_le_const hε

theorem tendsto_average (ν : ι → Measure X) [∀ i,IsProbabilityMeasure (ν i)]
    (l : Filter ι) (x : X) (hc : ConcentratesAt ν l x) (F : X → E) (hF : Continuous F) :
    Tendsto (fun i ↦ ∫ t,F t ∂ν i) l (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : {t : X | ‖F t-F x‖ < ε/2} ∈ 𝓝 x := by
    have h := hF.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (F x) (half_pos hε))
    change {t : X | dist (F t) (F x) < ε/2} ∈ 𝓝 x at h
    simpa only [dist_eq_norm] using h
  filter_upwards [hc _ hU] with i hi
  rw [dist_eq_norm]
  exact (average_sub_norm_le (ν i) F hF x (hi.mono (fun _ ht ↦ ht.le))).trans_lt (half_lt_self hε)

end ANNS.ConcentratingAverages
