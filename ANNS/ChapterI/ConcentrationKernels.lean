module

public import ANNS.ChapterI.ConcentratingAverages

/-! # Shrinking kernel supports and quotient pushforward

Support in shrinking metric balls implies concentration. Continuous quotient
maps preserve it, allowing Euclidean smoothing kernels to average L² classes
on the actual compact quotient torus.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory

namespace ANNS.ConcentratingAverages

theorem concentratesAt_of_shrinking_balls {X ι : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (ν : ι → Measure X) (l : Filter ι) (x : X) (r : ι → ℝ)
    (hr : Tendsto r l (𝓝 0)) (hs : ∀ i,∀ᵐ t ∂ν i,dist t x ≤ r i) : ConcentratesAt ν l x := by
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  filter_upwards [(tendsto_order.mp hr).2 ε hε] with i hi
  exact (hs i).mono (fun t ht ↦ hsub (show t ∈ Metric.ball x ε from ht.trans_lt hi))

theorem ConcentratesAt.map {X Y ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : ι → Measure X} {l : Filter ι} {x : X} (hc : ConcentratesAt ν l x)
    (q : X → Y) (hq : Continuous q) : ConcentratesAt (fun i ↦ (ν i).map q) l (q x) := by
  intro U hU
  obtain ⟨V,hVU,hV,hxV⟩ := mem_nhds_iff.mp hU
  have hpre : q ⁻¹' V ∈ 𝓝 x := hq.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)
  filter_upwards [hc _ hpre] with i hi
  have hv : ∀ᵐ y ∂(ν i).map q,y ∈ V := (ae_map_iff hq.measurable.aemeasurable hV.measurableSet).mpr hi
  exact hv.mono (fun _ hy ↦ hVU hy)

end ANNS.ConcentratingAverages
