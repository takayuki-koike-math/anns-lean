module

public import ANNS.ChapterII.CompatibleClosedBranches

/-! # ANNS II.3.63(ii). Extension along a closed locally finite cover -/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace ANNS.ChapterII

universe u v w

namespace GermRule
variable {X : Type u} [TopologicalSpace X] {T : X → Type v} [∀ x, Zero (T x)]
    {ι : Type w} (P : GermRule X T) (D : ι → Set X) (Q : ∀ x, T x → Prop)

theorem closed_induction {K : Set X} (hc : ∀ i, IsClosed (D i)) (hl : LocallyFinite D)
    (hcov : K ⊆ ⋃ i, D i)
    (step : ∀ i (L : Set X) (s : ∀ x, T x), IsClosed L → P.Good Q L s →
      ∃ t, P.Good Q (D i) t ∧ ∀ x ∈ D i ∩ L, t x = s x) :
    ∃ s, P.Good Q K s := by
  obtain ⟨A,ha⟩ := P.maximal_family D Q
  obtain ⟨L,s,hcL,hs,he⟩ := ha.1.assemble hc hl
  have hl' : K ⊆ L := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcov hx)
    obtain ⟨t,ht,heq⟩ := step i L s hcL hs
    have hh : P.Compatible D Q (insert (i,t) A) := by
      constructor
      · intro a h
        rcases mem_insert_iff.mp h with rfl | hm
        · exact ht
        · exact ha.1.1 a hm
      · intro a h b k y hy
        rcases mem_insert_iff.mp h with rfl | hm <;> rcases mem_insert_iff.mp k with rfl | hn
        · rfl
        · obtain ⟨hy',h'⟩ := he b hn y hy.2
          exact (heq y ⟨hy.1,hy'⟩).trans h'
        · obtain ⟨hy',h'⟩ := he a hm y hy.1
          exact ((heq y ⟨hy.2,hy'⟩).trans h').symm
        · exact ha.1.2 a hm b hn y hy
    have hm := ha.2 hh (subset_insert (i,t) A) (mem_insert (i,t) A)
    exact (he _ hm x hi).1
  exact ⟨s,hs.1.restrict hl' (fun _ _ ↦ rfl), fun x hx ↦ hs.2 x (hl' hx)⟩

end GermRule

end ANNS.ChapterII
