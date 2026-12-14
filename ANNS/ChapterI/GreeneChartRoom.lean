module

public import ANNS.ChapterI.GreeneRoom
public import ANNS.ChapterI.OpenChartPreimageHomeomorph

/-! # Coordinate balls as simply connected domains with removable compact cores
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
open EllipticLocal CoordinatePDE

open Metric
variable {M : Type*} [TopologicalSpace M] {K L U V D : Set M}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [T2Space M]

theorem room_ball (he : 1 < Module.rank ℝ E) (e : OpenPartialHomeomorph M E)
    {z : E} {r : ℝ} (hr : 0 < r) (hs : ball z r ⊆ e.target) :
    Room (e.source ∩ e ⁻¹' ball z r) := by
  refine ⟨e.isOpen_inter_preimage isOpen_ball,?_,?_⟩
  · let W : Opens E := ⟨ball z r,isOpen_ball⟩
    let : ContractibleSpace W := (convex_ball z r).contractibleSpace ⟨z,mem_ball_self hr⟩
    let : ContractibleSpace ↥(e.source ∩ e ⁻¹' ball z r) :=
      OpenChartDomains.preimage_contractible e W hs
    infer_instance
  · intro K hc hk h
    have ht := e.continuousOn.mono (h.trans inter_subset_left)
    obtain ⟨x,hx,hm⟩ := hk.exists_isMaxOn hc.nonempty
      ((continuous_id.dist (continuous_const (y := z))).comp_continuousOn ht)
    let R := dist (e x) z
    have hR : R < r := mem_ball.mp (h hx).2
    have hv : closedBall z R ⊆ ball z r := closedBall_subset_ball hR
    have hd : closedBall z R ⊆ e.symm.source := hv.trans hs
    refine ⟨e.symm '' closedBall z R,?_,?_,
      (isCompact_closedBall z R).image_of_continuousOn (e.continuousOn_symm.mono hd),
      fun _ ↦ nonseparating_disc he e.symm dist_nonneg hd⟩
    · exact fun y hy ↦ ⟨e y,mem_closedBall.mpr (hm hy),e.left_inv (h hy).1⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact ⟨e.map_target (hd hy),show e (e.symm y) ∈ ball z r by
        rw [e.right_inv (hd hy)]; exact hv hy⟩

theorem small_room [ChartedSpace E M] (he : 1 < Module.rank ℝ E)
    (x : M) (hu : U ∈ 𝓝 x) :
    ∃ D : Set M, Room D ∧ x ∈ D ∧ D ⊆ U ∧ IsCompact (closure D) := by
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hx
  have h : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e x) :=
    inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds
      (by rwa [e.left_inv hx]))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp h
  have hq := ball_subset_closedBall.trans hs
  refine ⟨_,room_ball he e hr (hq.trans inter_subset_left),⟨hx,mem_ball_self hr⟩,?_,?_⟩
  · intro y hy
    simpa only [mem_preimage,e.left_inv hy.1] using (hq hy.2).2
  · have hh := (isCompact_closedBall _ _).image_of_continuousOn
      (e.continuousOn_symm.mono (hs.trans inter_subset_left))
    exact hh.of_isClosed_subset isClosed_closure
      (closure_minimal (fun y hy ↦ ⟨e y,ball_subset_closedBall hy.2,e.left_inv hy.1⟩) hh.isClosed)

end ANNS.GreeneWu
