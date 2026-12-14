module

public import ANNS.ChapterI.GraphPieces

/-! # The weak topology for arbitrary one-dimensional CW complexes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.CWGraph

open Metric
variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev Segment := Icc (-1 : ℝ) 1

theorem path_continuous (e : Edge X) : ContinuousOn (path e) Segment :=
  (Topology.RelCWComplex.continuousOn 1 e).comp
    (show Continuous constant from continuous_pi fun _ ↦ continuous_id).continuousOn
    (fun _ h ↦ (closed_iff _).mpr h)

theorem closed_edge (e : Edge X) :
    closedCell 1 e = range (Segment.domRestrict (path e)) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    have ht := (closed_iff (u 0)).mp (by rwa [const_zero])
    exact ⟨⟨u 0,ht⟩,congrArg (Topology.RelCWComplex.map 1 e) (const_zero u)⟩
  · rintro ⟨s,rfl⟩
    exact ⟨_,(closed_iff _).mpr s.property,rfl⟩

theorem continuous_of_edges {Y : Type*} [TopologicalSpace Y] [T2Space X]
    (h : OneDimensional X) {f : X → Y} (hf : ∀ e : Edge X, ContinuousOn (f ∘ path e) Segment) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro B hB
  apply (CWComplex.closed univ _ (subset_univ _)).mpr
  intro n i
  match n with
  | 0 =>
    rw [closedCell_zero_eq_singleton]
    exact ((finite_singleton _).subset inter_subset_right).isClosed
  | 1 =>
    let g := Segment.domRestrict (path i)
    have hc : Continuous (f ∘ g) := continuousOn_iff_continuous_domRestrict.mp (hf i)
    have hg : Continuous g := continuousOn_iff_continuous_domRestrict.mp (path_continuous i)
    rw [closed_edge]
    have he : f ⁻¹' B ∩ range g = g '' ((f ∘ g) ⁻¹' B) := by
      rw [preimage_comp,image_preimage_eq_inter_range]
    rw [he]
    exact ((hB.preimage hc).isCompact.image hg).isClosed
  | n+2 => exact ((h _ (by omega)).false i).elim

end ANNS.CWGraph
