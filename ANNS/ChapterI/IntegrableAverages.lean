module

public import ANNS.ChapterI.ConcentratingAverages

/-! # Concentrating averages without a compact ambient space

Only the actual integrability of the orbit is needed. This version applies
to L2 translations on Euclidean space as well as on compact quotients.
-/

@[expose] public section
noncomputable section
open Set Function Filter Topology MeasureTheory

namespace ANNS.ConcentratingAverages

variable {X ι E : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [TopologicalSpace X] in
theorem average_sub_norm_le_of_integrable (ν : Measure X) [IsProbabilityMeasure ν]
    (F : X → E) (hi : Integrable F ν) (x : X) {ε : ℝ}
    (hε : ∀ᵐ t ∂ν,‖F t-F x‖ ≤ ε) : ‖(∫ t,F t ∂ν)-F x‖ ≤ ε := by
  have he : (∫ t,F t ∂ν)-F x=∫ t,F t-F x ∂ν := by
    rw [integral_sub hi (integrable_const _)]
    simp
  rw [he]
  simpa using norm_integral_le_of_norm_le_const hε

theorem tendsto_average_of_integrable (ν : ι → Measure X) [∀ i,IsProbabilityMeasure (ν i)]
    (l : Filter ι) (x : X) (hc : ConcentratesAt ν l x) (F : X → E)
    (hF : ContinuousAt F x) (hi : ∀ i,Integrable F (ν i)) :
    Tendsto (fun i ↦ ∫ t,F t ∂ν i) l (𝓝 (F x)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hU : {t : X | ‖F t-F x‖ < ε/2} ∈ 𝓝 x := by
    have h := hF.preimage_mem_nhds (Metric.ball_mem_nhds (F x) (half_pos hε))
    change {t : X | dist (F t) (F x) < ε/2} ∈ 𝓝 x at h
    simpa only [dist_eq_norm] using h
  filter_upwards [hc _ hU] with i hh
  rw [dist_eq_norm]
  exact (average_sub_norm_le_of_integrable (ν i) F (hi i) x
    (hh.mono (fun _ ht ↦ ht.le))).trans_lt (half_lt_self hε)

end ANNS.ConcentratingAverages
