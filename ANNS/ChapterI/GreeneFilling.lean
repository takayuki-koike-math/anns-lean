module

public import ANNS.ChapterI.GreeneFrontier

/-! # Greene–Wu Lemma 8 — compactness of the filled set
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
variable [T2Space M] [LocallyConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M]

theorem fill_compact (X : CompactExhaustion M) (hk : IsCompact K) :
    IsCompact (fill K) := by
  classical
  obtain ⟨n,hn⟩ := X.exists_superset_of_isCompact hk
  let L := X (n+1)
  have hl := X.isCompact (n+1)
  have hh : K ⊆ interior L := hn.trans (X.subset_interior_succ n)
  let C := connectedComponentIn Kᶜ
  obtain ⟨s,hs⟩ := (hl.diff isOpen_interior).elim_finite_subcover C
    (fun _ ↦ hk.isClosed.isOpen_compl.connectedComponentIn) (by
      intro x hx
      exact mem_iUnion.mpr ⟨x,mem_connectedComponentIn (fun h ↦ hx.2 (hh h))⟩)
  let I := {x | x ∈ s ∧ IsCompact (closure (C x))}
  have hi : I.Finite := s.finite_toSet.subset fun _ h ↦ h.1
  have hU : IsCompact (⋃ x ∈ I,closure (C x)) := hi.isCompact_biUnion fun _ h ↦ h.2
  apply (hl.union hU).of_isClosed_subset (fill_closed hk.isClosed)
  intro x hx
  by_cases hz : x ∈ L
  · exact Or.inl hz
  have hc := hx.resolve_left (fun h ↦ hz (interior_subset (hh h)))
  obtain ⟨y,hy,hy'⟩ := component_crosses hk.isClosed hl.isClosed hh hz hc
  obtain ⟨z,hz',hyz⟩ := mem_iUnion₂.mp (hs hy)
  have he : C z = C x := (connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hy').symm
  refine Or.inr (mem_iUnion₂.mpr ⟨z,⟨hz',by rw [he]; exact hc⟩,?_⟩)
  rw [he]
  exact subset_closure (mem_connectedComponentIn (fun h ↦ hz (interior_subset (hh h))))

omit [T2Space M] [LocallyConnectedSpace M] [PreconnectedSpace M] [NoncompactSpace M] in
theorem fill_saturated {S : Set M} (hs : IsPreconnected S)
    (h : Disjoint S K ∨ S ⊆ K) : Disjoint S (fill K) ∨ S ⊆ fill K := by
  rcases h with he|he
  · by_cases ht : Disjoint S (fill K)
    · exact Or.inl ht
    obtain ⟨x,hx,hf⟩ := not_disjoint_iff.mp ht
    have hc := hf.resolve_left (disjoint_left.mp he hx)
    have hh := hs.subset_connectedComponentIn hx (show S ⊆ Kᶜ from disjoint_left.mp he)
    right
    intro y hy
    right
    change IsCompact (closure (connectedComponentIn Kᶜ y))
    rw [← connectedComponentIn_eq (hh hy)]
    exact hc
  · exact Or.inr (he.trans (subset_fill K))

end ANNS.GreeneWu
