module

public import ANNS.ChapterI.GreeneNoHoles
public import ANNS.ChapterI.GreeneAnnulus

/-! # Adding disjoint closed coordinate balls preserves the Runge condition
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

namespace ANNS.GreeneWu
open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {M : Type*} [TopologicalSpace M] [T2Space M] [FiniteDimensional ℝ E] {K : Set M}

open Metric

theorem NoHoles.add_disc (hk : NoHoles K) (he : 1 < Module.rank ℝ E)
    (e : OpenPartialHomeomorph E M) (x : E) {r R : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (hb : ball x R ⊆ e.source) (hs : e '' ball x R ⊆ Kᶜ) :
    NoHoles (K ∪ e '' closedBall x r) := by
  have h₁ := closedBall_subset_ball hrR (x := x)
  have hc := (isCompact_closedBall x r).image_of_continuousOn (e.continuousOn.mono (h₁.trans hb))
  refine hk.attach hc hc.isClosed ?_ hs ?_
  · rintro _ ⟨y,hy,rfl⟩
    exact mem_interior_iff_mem_nhds.mpr (e.image_mem_nhds (hb (h₁ hy))
      (isOpen_ball.mem_nhds (h₁ hy)))
  · have hi := (e.injOn.mono hb).image_sdiff (t := closedBall x r)
    rw [inter_eq_self_of_subset_right h₁] at hi
    rw [← hi]
    exact (shell he x hr).image e (e.continuousOn.mono (sdiff_subset.trans hb))

theorem NoHoles.add_point (hk : NoHoles K) (hc : IsClosed K) (he : 1 < Module.rank ℝ E)
    [ChartedSpace E M] {x : M} (hx : x ∉ K) : NoHoles (K ∪ {x}) := by
  let e := chartAt E x
  have hx' := mem_chart_source E x
  have ht := e.map_source hx'
  have hn : e.target ∩ e.symm ⁻¹' Kᶜ ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds
      (hc.isOpen_compl.mem_nhds (by rw [e.left_inv hx']; exact hx)))
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp hn
  have h := hk.add_disc he e.symm (e x) (le_refl 0) hR
    (fun _ hy ↦ (hb hy).1) (image_subset_iff.mpr (fun _ hy ↦ (hb hy).2))
  rwa [closedBall_zero,image_singleton,e.left_inv hx'] at h

theorem noHoles_pair [PreconnectedSpace M] [NoncompactSpace M] [ChartedSpace E M]
    (he : 1 < Module.rank ℝ E) (x y : M) (hxy : x ≠ y) : NoHoles ({x,y} : Set M) := by
  have hy : NoHoles ({y} : Set M) := by
    simpa using noHoles_empty.add_point isClosed_empty he (x := y) (by simp)
  simpa only [union_comm,singleton_union] using
    hy.add_point isClosed_singleton he (x := x) hxy

end ANNS.GreeneWu
