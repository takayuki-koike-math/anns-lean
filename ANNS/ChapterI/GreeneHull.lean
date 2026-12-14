module

public import ANNS.ChapterI.GreeneNoHoles

/-! # Filling the relatively compact components of a complement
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

variable {M : Type*} [TopologicalSpace M] {K L : Set M}

def fill (K : Set M) : Set M :=
  K ∪ {x | IsCompact (closure (connectedComponentIn Kᶜ x))}

theorem subset_fill (K : Set M) : K ⊆ fill K := subset_union_left

theorem fill_mono (h : K ⊆ L) : fill K ⊆ fill L := by
  rintro x (hx|hx)
  · exact Or.inl (h hx)
  · exact Or.inr ((show IsCompact (closure (connectedComponentIn Kᶜ x)) from hx).of_isClosed_subset
      isClosed_closure (closure_mono (connectedComponentIn_mono x (compl_subset_compl.mpr h))))

theorem outer_component {x : M} (hx : x ∉ fill K) :
    connectedComponentIn Kᶜ x ⊆ (fill K)ᶜ := by
  intro y hy
  rintro (h|h)
  · exact connectedComponentIn_subset _ _ hy h
  · apply hx
    right
    change IsCompact (closure (connectedComponentIn Kᶜ x))
    rw [connectedComponentIn_eq hy]
    exact h

theorem fill_noHoles (K : Set M) : NoHoles (fill K) := by
  intro W ho hw hf ht
  apply eq_empty_of_forall_notMem
  intro x hx
  have hs := outer_component (hw hx)
  have he : connectedComponentIn Kᶜ x ⊆ W := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) ?_
        ⟨x,mem_connectedComponentIn (fun h ↦ hw hx (Or.inl h)),hx⟩
    intro y hy
    by_cases hz : y ∈ closure W
    · exact Or.inl ((hf hz).resolve_right (hs hy))
    · exact Or.inr hz
  exact hw hx (Or.inr (ht.of_isClosed_subset isClosed_closure (closure_mono he)))

theorem fill_closed [LocallyConnectedSpace M] (hk : IsClosed K) : IsClosed (fill K) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  exact mem_of_superset ((hk.isOpen_compl.connectedComponentIn (x := x)).mem_nhds
    (mem_connectedComponentIn (fun h ↦ hx (Or.inl h)))) (outer_component hx)

end ANNS.GreeneWu
