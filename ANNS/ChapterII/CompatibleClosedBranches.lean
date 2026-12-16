module

public import ANNS.ChapterII.ClosedGermExtension
public import Mathlib.Order.Zorn

/-! # ANNS II.3.63(ii). Compatible choices on locally finite closed covers -/

@[expose] public section
noncomputable section

open Filter Set Topology

namespace ANNS.ChapterII

universe u v w

namespace GermRule
variable {X : Type u} [TopologicalSpace X] {T : X → Type v} [∀ x, Zero (T x)]
    {ι : Type w} (P : GermRule X T) (D : ι → Set X) (Q : ∀ x, T x → Prop)

def Good (L : Set X) (r : ∀ x, T x) : Prop :=
  P.Along L r ∧ ∀ x ∈ L, Q x (r x)

def Compatible (A : Set (ι × (∀ x, T x))) : Prop :=
  (∀ a ∈ A, P.Good Q (D a.1) a.2) ∧
  ∀ a ∈ A, ∀ b ∈ A, ∀ x ∈ D a.1 ∩ D b.1, a.2 x = b.2 x

omit [∀ x, Zero (T x)] in
theorem maximal_family : ∃ A, Maximal (P.Compatible D Q) A := by
  apply zorn_subset {A | P.Compatible D Q A}
  intro c hc ht
  refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ h ↦ subset_sUnion_of_mem h⟩
  · intro a ha
    obtain ⟨U,hU,ha⟩ := mem_sUnion.mp ha
    exact (hc hU).1 a ha
  · intro a ha b hb x hx
    obtain ⟨U,hU,ha⟩ := mem_sUnion.mp ha
    obtain ⟨V,hV,hb⟩ := mem_sUnion.mp hb
    rcases ht.total hU hV with huv | hvu
    · exact (hc hV).2 a (huv ha) b hb x hx
    · exact (hc hU).2 a ha b (hvu hb) x hx

variable {P D Q}

theorem Compatible.assemble {A : Set (ι × (∀ x, T x))} (h : P.Compatible D Q A)
    (hc : ∀ i, IsClosed (D i)) (hl : LocallyFinite D) :
    ∃ (L : Set X) (s : ∀ x, T x), IsClosed L ∧ P.Good Q L s ∧
      ∀ a ∈ A, ∀ x ∈ D a.1, x ∈ L ∧ s x = a.2 x := by
  classical
  let J : Set ι := Prod.fst '' A
  let E : J → Set X := fun j ↦ D j.val
  let L := ⋃ j, E j
  have cl : ∀ i, IsClosed (E i) := fun i ↦ hc i.val
  have lf : LocallyFinite E := hl.comp_injective Subtype.val_injective
  have ex (x : X) (hx : x ∈ L) : ∃ a ∈ A, x ∈ D a.1 := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    obtain ⟨a,ha,he⟩ := j.property
    exact ⟨a,ha,he.symm ▸ (show x ∈ D j.val from hj)⟩
  let s : ∀ x, T x := fun x ↦ if hx : x ∈ L then (ex x hx).choose.2 x else 0
  have eq (a) (ha : a ∈ A) (x : X) (hx : x ∈ D a.1) : x ∈ L ∧ s x = a.2 x := by
    have hm : x ∈ L := mem_iUnion.mpr ⟨⟨a.1,mem_image_of_mem _ ha⟩,hx⟩
    refine ⟨hm,?_⟩
    dsimp only [s]
    rw [dite_eq_left hm]
    exact h.2 _ (ex x hm).choose_spec.1 a ha x ⟨(ex x hm).choose_spec.2,hx⟩
  refine ⟨L,s,lf.isClosed_iUnion cl,⟨P.along_iUnion E cl lf ?_,?_⟩,eq⟩
  · intro j
    obtain ⟨a,ha,he⟩ := j.property
    have e : E j = D a.1 := congrArg D he.symm
    rw [e]
    exact (h.1 a ha).1.restrict (Subset.refl _) (fun x hx ↦ (eq a ha x hx).2.symm)
  · intro x hx
    obtain ⟨a,ha,hm⟩ := ex x hx
    rw [(eq a ha x hm).2]
    exact (h.1 a ha).2 x hm

end GermRule

end ANNS.ChapterII
