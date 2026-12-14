module

public import ANNS.ChapterI.GreeneRemovable
public import ANNS.ChapterI.GreeneRungePaths

/-! # The filled hull of a continuum and nesting of disjoint cores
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


variable [LocallyPathConnectedSpace M]

theorem fill_id (hk : IsClosed K) (hh : NoHoles K) : fill K = K := by
  refine Subset.antisymm (fun x hx ↦ ?_) (subset_fill _)
  by_contra h
  exact hh.component_noncompact hk h (hx.resolve_left h)

theorem fill_exterior_open (hk : IsClosed K) : IsOpen (fill K \ K) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hs := hk.isOpen_compl.connectedComponentIn (x := x)
  have hm : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn hx.2
  have hf := fill_saturated isPreconnected_connectedComponentIn
    (Or.inl (disjoint_left.mpr (show connectedComponentIn Kᶜ x ⊆ Kᶜ from
      connectedComponentIn_subset _ _)))
  exact mem_of_superset (hs.mem_nhds hm) fun y hy ↦
    ⟨(hf.resolve_left (fun h ↦ disjoint_left.mp h hm hx.1)) hy,connectedComponentIn_subset _ _ hy⟩

theorem fill_connected [PreconnectedSpace M] (hk : IsClosed K) (hc : IsConnected K) :
    IsConnected (fill K) := by
  refine ⟨hc.1.mono (subset_fill K),?_⟩
  rw [isPreconnected_iff_subset_of_disjoint]
  intro A B ha hb hs hd
  have aux (P Q : Set M) (hp : IsOpen P) (hq : IsOpen Q)
      (ht : fill K ⊆ P ∪ Q) (he : fill K ∩ (P ∩ Q) = ∅) (hh : K ⊆ P) :
      fill K ⊆ P := by
    have h1 : fill K \ P = (fill K \ K) ∩ Q := by
      ext z
      have hz : z ∈ fill K → z ∈ P ∨ z ∈ Q := fun h ↦ ht h
      have hz' : z ∉ fill K ∩ (P ∩ Q) := by simp only [he,notMem_empty,not_false_eq_true]
      have hk' : z ∈ K → z ∈ P := fun h ↦ hh h
      grind
    have h2 : IsClopen (fill K \ P) :=
      ⟨(fill_closed hk).sdiff hp,by rw [h1]; exact (fill_exterior_open hk).inter hq⟩
    obtain ⟨x,hx⟩ := hc.nonempty
    by_contra hn
    obtain ⟨y,hy,hny⟩ := not_subset.mp hn
    have hl := h2.eq_univ ⟨y,hy,hny⟩
    exact (show x ∈ fill K \ P by rw [hl]; trivial).2 (hh hx)
  have hd' : K ∩ (A ∩ B) = ∅ :=
    subset_empty_iff.mp ((inter_subset_inter_left _ (subset_fill K)).trans hd.subset)
  rcases isPreconnected_iff_subset_of_disjoint.mp hc.2 _ _ ha hb ((subset_fill K).trans hs) hd'
    with h|h
  · exact Or.inl (aux A B ha hb hs hd h)
  · exact Or.inr (aux B A hb ha (by rwa [union_comm]) (by rwa [inter_comm B]) h)

theorem nested [PreconnectedSpace M] (hl : IsClosed L) (hc : IsConnected K)
    (hd : IsConnected L) (h : Disjoint K L) :
    Disjoint (fill K) (fill L) ∨ fill K ⊆ fill L ∨ fill L ⊆ fill K := by
  rcases fill_saturated hc.2 (.inl h) with h1|h1
  · rcases fill_saturated (fill_connected hl hd).2 (.inl h1.symm) with h2|h2
    · exact Or.inl h2.symm
    · exact Or.inr (Or.inr h2)
  · exact Or.inr (Or.inl ((fill_mono h1).trans
      (fill_id (fill_closed hl) (fill_noHoles L)).subset))

end ANNS.GreeneWu
