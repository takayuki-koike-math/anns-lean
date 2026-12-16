module

public import ANNS.ChapterII.FaceNeighborhoodComparison
public import ANNS.ChapterI.GreeneOpenCells

/-! # ANNS II.3.117. Closed stars give compact neighborhoods for II.3.118. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open ANNS.SimplicialStars Set Topology Filter
open scoped Classical
universe u v
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (T : Triangulation X ι)


open GreeneWu.Stars

theorem compact_star (v : T.Vertex) : IsCompact (closure (T.openStar v)) := by
  have := metric T
  have hc := (compact_block T.locallyFinite v).image T.homeomorph.symm.continuous
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  exact fun x hx ↦ ⟨T.homeomorph x,subset_block v hx,T.homeomorph.symm_apply_apply x⟩

include T in
theorem locally_compact : LocallyCompactSpace X := by
  have := metric T
  have : WeaklyLocallyCompactSpace X := by
    constructor
    intro x
    obtain ⟨v,hv⟩ := mem_iUnion.mp (T.iUnion_openStar.symm ▸ (mem_univ x) :
      x ∈ ⋃ v, T.openStar v)
    exact ⟨closure (T.openStar v),compact_star T v,
      mem_of_superset ((T.isOpen_openStar v).mem_nhds hv) subset_closure⟩
  infer_instance

end ANNS.ChapterII.FaceNeighborhood
