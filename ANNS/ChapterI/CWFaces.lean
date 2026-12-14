module

public import ANNS.ChapterI.CWSimplicial

/-! # Face poset recovered from the characteristic cells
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

namespace ANNS.SimplicialStars.Cells.Structure

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
variable (T : Structure X)

theorem nonempty (i : Index X) : (T.nodes i).Nonempty :=
  Finset.card_pos.mp (by rw [T.size]; exact Nat.succ_pos _)

theorem subset_cell (s : Finset (Nodes X)) (hs : s.Nonempty)
    (i : Index X) (hi : s ⊆ T.nodes i) : ∃ j, T.nodes j = s := by
  by_cases h : T.nodes i ⊆ s
  · exact ⟨i,Finset.Subset.antisymm h hi⟩
  obtain ⟨v,hv,hvs⟩ := Finset.not_subset.mp h
  have hlt : 1 < (T.nodes i).card := lt_of_le_of_lt (Finset.card_pos.mpr hs)
    (Finset.card_lt_card ⟨hi,h⟩)
  obtain ⟨j,hj⟩ := T.facet i v hv hlt
  have hsub : s ⊆ T.nodes j := by
    rw [hj]
    intro w hw
    exact Finset.mem_erase.mpr ⟨fun e ↦ hvs (e ▸ hw), hi hw⟩
  exact subset_cell s hs j hsub
termination_by (T.nodes i).card
decreasing_by rw [hj]; exact Finset.card_lt_card (Finset.erase_ssubset hv)

def complex : PreAbstractSimplicialComplex (Nodes X) where
  faces := range T.nodes
  isRelLowerSet_faces := by
    rintro _ ⟨i,rfl⟩
    exact ⟨T.nonempty i,fun s h hs ↦ T.subset_cell s hs i h⟩

theorem singleton (v : Nodes X) : ({v} : Finset (Nodes X)) ∈ T.complex.faces := by
  have hv : v ∈ T.nodes ⟨0,v⟩ := (T.nodes_iff _ _).mpr Subset.rfl
  exact T.subset_cell _ (Finset.singleton_nonempty v) ⟨0,v⟩ (Finset.singleton_subset_iff.mpr hv)

theorem cell_iff {s : Finset (Nodes X)} {n : ℕ} (hs : s.card = n+1) :
    s ∈ T.complex.faces ↔ ∃ j : cell (univ : Set X) n, T.nodes ⟨n,j⟩ = s := by
  constructor
  · rintro ⟨⟨k,i⟩,rfl⟩
    have he := T.size ⟨k,i⟩
    have e : k = n := Nat.succ.inj (he.symm.trans hs)
    subst k
    exact ⟨i,rfl⟩
  · rintro ⟨j,rfl⟩
    exact ⟨⟨n,j⟩,rfl⟩

end ANNS.SimplicialStars.Cells.Structure
