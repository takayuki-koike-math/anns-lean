module

public import ANNS.Riemann.BandDisc
public import ANNS.Riemann.PlanePieces

/-!
# Transporting closed discs through a coordinate chart

A disc domain whose entire closure stays inside the chart target can be
pulled back together with its parametrization and its frontier. This applies
to the sheared coordinates on each panel.
-/

@[expose] public section

open Set Metric

namespace ANNS.Riemann

namespace IsDiscDomain

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {V : Set X}
    (hV : IsDiscDomain V)
include hV

theorem isCompact_closure : IsCompact (closure V) := by
  obtain ⟨d, _⟩ := hV.2.2
  let := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  exact isCompact_iff_compactSpace.mpr d.compactSpace

variable [T2Space Y]

theorem closure_symm_image (e : OpenPartialHomeomorph Y X) (ht : closure V ⊆ e.target) :
    closure (e.symm '' V) = e.symm '' closure V := by
  have hc : ContinuousOn e.symm (closure V) := e.symm.continuousOn.mono ht
  exact Subset.antisymm (closure_minimal (image_mono subset_closure)
    (hV.isCompact_closure.image_of_continuousOn hc).isClosed) hc.image_closure

/-- The same closed unit disc parametrizes the pullback, including all boundary points. -/
theorem symm_image (e : OpenPartialHomeomorph Y X) (ht : closure V ⊆ e.target) :
    IsDiscDomain (e.symm '' V) := by
  have hvt : V ⊆ e.target := subset_closure.trans ht
  have ho := e.isOpen_image_symm_of_subset_target hV.1 hvt
  have hc := hV.closure_symm_image e ht
  refine ⟨ho, Subset.antisymm ?_ ho.subset_interior_closure, ?_⟩
  · rw [hc]
    have hs : e.symm '' closure V ⊆ e.source := by
      rw [e.symm_image_eq_source_inter_preimage ht]
      exact inter_subset_left
    have his := interior_subset.trans hs
    have hm : e '' interior (e.symm '' closure V) ⊆ closure V := by
      rintro _ ⟨y, hy, rfl⟩
      have hy' := interior_subset hy
      rw [e.symm_image_eq_source_inter_preimage ht] at hy'
      exact hy'.2
    have hi := interior_maximal hm (e.isOpen_image_of_subset_source isOpen_interior his)
    rw [hV.2.1] at hi
    exact fun y hy => ⟨e y, hi (mem_image_of_mem _ hy), e.left_inv (his hy)⟩
  · obtain ⟨d, hd⟩ := hV.2.2
    refine ⟨d.trans (e.symm.homeomorphOfImageSubsetSource ht hc.symm), fun z => ?_⟩
    exact (e.symm.injOn.mem_image_iff hvt (ht (d z).property)).trans (hd z)

theorem frontier_symm_image (e : OpenPartialHomeomorph Y X) (ht : closure V ⊆ e.target) :
    frontier (e.symm '' V) = e.symm '' frontier V := by
  rw [(hV.symm_image e ht).1.frontier_eq, hV.closure_symm_image e ht, hV.1.frontier_eq]
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, fun h =>
      hn (e.symm.injOn.mem_of_mem_image (subset_closure.trans ht) (ht hx) h)⟩

end IsDiscDomain

namespace DiscAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [T2Space Y]
    (A : DiscAtlas Y) {s : Fin A.size → ℝ}

theorem planePanel_subset_target (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    A.planePanel s i k ⊆ ((A.patch i).chart.transHomeomorph (shear k)).target := by
  rintro _ ⟨x, hx, rfl⟩
  exact ((A.patch i).chart.transHomeomorph (shear k)).map_source (A.panel_subset_source hs i hx)

theorem symm_image_planePiece (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    ((A.patch i).chart.transHomeomorph (shear k)).symm '' A.planePiece s i k = A.piece s i :=
  ((A.patch i).chart.transHomeomorph (shear k)).symm_image_image_of_subset_source
    ((A.piece_subset_panel s i).trans (A.panel_subset_source hs i))

theorem symm_image_planePanel (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    ((A.patch i).chart.transHomeomorph (shear k)).symm '' A.planePanel s i k = A.panel s i :=
  ((A.patch i).chart.transHomeomorph (shear k)).symm_image_image_of_subset_source
    (A.panel_subset_source hs i)

end DiscAtlas

end ANNS.Riemann
