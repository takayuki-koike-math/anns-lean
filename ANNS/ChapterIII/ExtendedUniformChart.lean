module

public import ANNS.ChapterIII.ExtendedSegment
public import ANNS.ChapterIII.ExtendedChartDerivative

/-! # ANNS III.2.107, generalizing I.8.63 (RiemannianUniformChart). Coordinate neighborhoods with universal constants in both estimates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold

namespace ANNS.ChapterIII.ExtendedCutoff
open Metric Manifold

open scoped Bundle ENNReal NNReal
variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {M : Type*} [EMetricSpace M] [ChartedSpace G M]
    [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "I" => 𝓘(ℝ,G)
variable [IsManifold 𝓘(ℝ,G) ∞ M] [IsContinuousRiemannianBundle G (fun x : M ↦ TangentSpace 𝓘(ℝ,G) x)]
local notation "F" => TangentSpace I
variable [IsRiemannianManifold 𝓘(ℝ,G) M]

structure Controlled (x : M) (U : Set M) : Prop where
  source : U ⊆ (chartAt G x).source
  bound : ∀ y ∈ U,‖(frame (G := G) x).symm.toContinuousLinearMap ∘L forward (G := G) x y‖ < 2
  inverse : ∀ y ∈ U,∀ z ∈ U,edist y z ≤ ENNReal.ofReal (2 * dist (normal (G := G) x y) (normal (G := G) x z))

theorem controlled_chart (x : M) :
    ∃ U : Set M,IsOpen U ∧ x ∈ U ∧ Controlled (G := G) x U := by
  let e := extChartAt I x
  have ht : e.target ∈ 𝓝 (e x) := by
    simpa [e] using extChartAt_target_mem_nhdsWithin («I» := I) x
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp
    (inter_mem ht (eventually_backward (G := G) x))
  have hc : ContinuousAt e x := (contMDiffAt_extChartAt (n := ∞)).continuousAt
  obtain ⟨U,hU,ho,hx⟩ := _root_.mem_nhds_iff.mp
    (inter_mem (chart_source_mem_nhds G x) (inter_mem (eventually_forward (G := G) x)
      (hc.preimage_mem_nhds (ball_mem_nhds _ hr))))
  refine ⟨U,ho,hx,fun _ hy ↦ (hU hy).1,fun _ hy ↦ (hU hy).2.1,?_⟩
  intro y hy z hz
  have hy' : y ∈ e.source := by simpa [e] using (hU hy).1
  have hz' : z ∈ e.source := by simpa [e] using (hU hz).1
  have h := segment_bound x (z := e z) (w := e y) (fun a ha ↦ hb
    ((convex_ball _ _).segment_subset (hU hz).2.2 (hU hy).2.2 ha))
  change edist (e.symm (e z)) (e.symm (e y)) ≤ ENNReal.ofReal (2 * ‖(frame (G := G) x).symm (e y - e z)‖) at h
  rw [e.left_inv hz',e.left_inv hy',edist_comm,map_sub] at h
  rw [dist_eq_norm (normal (G := G) x y)]
  exact h

end ANNS.ChapterIII.ExtendedCutoff
