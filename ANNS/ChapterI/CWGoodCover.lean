module

public import ANNS.ChapterI.CWHomeomorph

/-! # ANNS I.7.20 — a good cover indexed by the original CW zero-cells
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

variable [T2Space X]

def U (v : Nodes X) : Set X := {x | 0 < T.coordinates x v}

theorem isOpen_U (v : Nodes X) : IsOpen (T.U v) :=
  isOpen_lt continuous_const
    ((continuous_apply v).comp (continuous_subtypeVal.comp T.continuous_realize))

omit [T2Space X] in
theorem covers : (⋃ v, T.U v) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨i,h⟩ := exists_disk x
  obtain ⟨v,_,hp⟩ := positive (T.on_face h)
  exact mem_iUnion.mpr ⟨v,hp⟩

theorem star_finite : LocallyFinite T.U := by
  let f : Nodes X → T.triangulation.Vertex := fun v ↦ ⟨v,T.singleton v⟩
  have hi : Injective f := fun v w h ↦ congrArg Subtype.val h
  apply (T.triangulation.locallyFinite_openStar.comp_injective hi).subset
  intro v x hx
  change ∀ i ∈ ({v} : Finset (Nodes X)), 0 < T.coordinates x i
  simpa only [Finset.mem_singleton,forall_eq] using (show 0 < T.coordinates x v from hx)

def starIso (s : Finset (Nodes X)) :
    ↥(⋂ v ∈ s,T.U v) ≃ₜ star T.complex s :=
  T.homeomorph.subtype fun x ↦ by
    simp only [mem_iInter,U,mem_ofPred_eq]
    rfl

theorem when_nonempty (s : Finset (Nodes X)) (hs : s.Nonempty) :
    (⋂ v ∈ s,T.U v).Nonempty ↔ s ∈ T.complex.faces := by
  rw [← star_nonempty_iff T.complex hs]
  exact ⟨fun ⟨x,hx⟩ ↦ ⟨_,((T.starIso s) ⟨x,hx⟩).property⟩,
    fun ⟨x,hx⟩ ↦ ⟨_,((T.starIso s).symm ⟨x,hx⟩).property⟩⟩

theorem contractible (s : Finset (Nodes X)) (hs : s.Nonempty)
    (h : (⋂ v ∈ s,T.U v).Nonempty) : ContractibleSpace ↥(⋂ v ∈ s,T.U v) := by
  let := star_contractible T.complex ((T.when_nonempty s hs).mp h)
  exact (T.starIso s).contractibleSpace

theorem star_contract (v : Nodes X) : ContractibleSpace ↥(T.U v) := by
  have h := (T.when_nonempty {v} (Finset.singleton_nonempty v)).mpr (T.singleton v)
  have he : (⋂ w ∈ ({v} : Finset (Nodes X)), T.U w) = T.U v := by ext; simp
  exact he ▸ T.contractible {v} (Finset.singleton_nonempty v) h

theorem meeting (s : Finset (Nodes X)) (n : ℕ) (hs : s.card = n+1) :
    (⋂ v ∈ s,T.U v).Nonempty ↔
      ∃ j : cell (univ : Set X) n, ∀ v : Nodes X, v ∈ s ↔ zeroCell v ⊆ closedCell n j := by
  rw [T.when_nonempty s (Finset.card_pos.mp (by omega)),T.cell_iff hs]
  apply exists_congr
  intro j
  rw [Finset.ext_iff]
  exact forall_congr' fun v ↦
    ⟨fun h ↦ h.symm.trans (T.nodes_iff ⟨n,j⟩ v),
      fun h ↦ (T.nodes_iff ⟨n,j⟩ v).trans h.symm⟩

include T in
/-- ANNS I.7.20(i–iii), with the given CW complex and its original zero-cells. -/
theorem lemma_7_20 :
    ∃ W : Nodes X → Set X, (∀ v, IsOpen (W v)) ∧ LocallyFinite W ∧ (⋃ v, W v) = univ ∧
      (∀ v, ContractibleSpace ↥(W v)) ∧
      (∀ s : Finset (Nodes X), s.Nonempty →
        (⋂ v ∈ s,W v) = ∅ ∨ ContractibleSpace ↥(⋂ v ∈ s,W v)) ∧
      ∀ (s : Finset (Nodes X)) (n : ℕ), s.card = n+1 →
        ((⋂ v ∈ s,W v).Nonempty ↔ ∃ j : cell (univ : Set X) n,
          ∀ v : Nodes X, v ∈ s ↔ zeroCell v ⊆ closedCell n j) := by
  refine ⟨T.U,T.isOpen_U,T.star_finite,T.covers,T.star_contract,?_,T.meeting⟩
  intro s hs
  by_cases h : (⋂ v ∈ s,T.U v).Nonempty
  · exact Or.inr (T.contractible s hs h)
  · exact Or.inl (not_nonempty_iff_eq_empty.mp h)

end ANNS.SimplicialStars.Cells.Structure
