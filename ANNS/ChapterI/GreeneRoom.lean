module

public import ANNS.ChapterI.GreeneFillExterior
public import ANNS.ChapterI.GreeneFillConnected

/-! # Filling compact connected sets inside simply connected coordinate domains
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


/-- A simply connected chart domain with arbitrarily large compact cores
whose removal preserves connectedness of any open neighbourhood. -/
structure Room (D : Set M) : Prop where
  isOpen : IsOpen D
  simple : SimplyConnectedSpace D
  enlarge : ∀ K : Set M, IsConnected K → IsCompact K → K ⊆ D →
    ∃ L : Set M, K ⊆ L ∧ L ⊆ D ∧ IsCompact L ∧
      ∀ U : Set M, IsOpen U → IsPreconnected U → L ⊆ U → IsPreconnected (U \ L)
variable [T2Space M] [LocallyPathConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M]

theorem Room.filled (hr : Room D) (hc : IsConnected K) (hk : IsCompact K) (ht : K ⊆ D) :
    fill K ⊆ D ∧ IsCompact (fill K) ∧
    ∀ U : Set M, IsOpen U → IsConnected U → fill K ⊆ U → IsPreconnected (U \ fill K) := by
  obtain ⟨L,hs,hD,hl,h⟩ := hr.enlarge K hc hk ht
  have he : NoHoles L := by
    simpa only [empty_union] using
      (noHoles_empty (M := M)).attach hl hl.isClosed (V := univ)
        (by simp) (by simp) (h _ isOpen_univ isPreconnected_univ (subset_univ _))
  have hh : fill K ⊆ L := (fill_mono hs).trans (fill_id hl.isClosed he).subset
  have hw := fill_closed hk.isClosed
  refine ⟨hh.trans hD,hl.of_isClosed_subset hw hh,fun U hu ha hi ↦ ?_⟩
  let := hr.simple
  have hd : IsPreconnected D := isPreconnected_iff_preconnectedSpace.mpr inferInstance
  exact removable hr.isOpen hw (fill_connected hk.isClosed hc) (hh.trans hD)
    ((fill_noHoles K).local_connected hw hr.isOpen hl hh hD (h _ hr.isOpen hd hD))
    hu ha.2 hi

end ANNS.GreeneWu
