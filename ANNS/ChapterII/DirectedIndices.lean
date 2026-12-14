module

public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Order.Cofinal
public import Mathlib.Data.Finset.Basic

/-! # ANNS II.3.18 and II.3.21: directed indices and filtered categories

Nonemptiness is explicit, including the common-upper-bound assertion for an
empty finite set. Cofinality is mathlib's actual order predicate. The category
is the ordinary thin category of the original order.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace ANNS.ChapterII

variable (I : Type*) [PartialOrder I]

def DirectedIndex : Prop := Nonempty I ∧ IsDirectedOrder I

abbrev CofinalIndices (S : Set I) : Prop := IsCofinal S

theorem directedIndex_iff : DirectedIndex I ↔
    Nonempty I ∧ ∀ i j : I, ∃ k, i ≤ k ∧ j ≤ k := by
  constructor
  · rintro ⟨hn, hd⟩
    let := hd
    exact ⟨hn, fun i j ↦ exists_ge_ge i j⟩
  · rintro ⟨hn, hd⟩
    exact ⟨hn, ⟨hd⟩⟩

theorem directed_finite_upper_bound [Nonempty I] [IsDirectedOrder I] (s : Finset I) :
    ∃ k, ∀ i ∈ s, i ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Classical.arbitrary I, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hal, hkl⟩ := exists_ge_ge a k
    refine ⟨l, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hal
    · exact (hk i hi).trans hkl

theorem directed_cofinal_subset [Nonempty I] [IsDirectedOrder I]
    (S : Set I) (hS : CofinalIndices I S) : DirectedIndex S := by
  refine ⟨hS.nonempty.to_subtype, ⟨?_⟩⟩
  intro i j
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i.val j.val
  obtain ⟨l, hlS, hkl⟩ := hS k
  exact ⟨⟨l, hlS⟩, hik.trans hkl, hjk.trans hkl⟩

theorem filtered_iff_directedIndex : IsFiltered I ↔ DirectedIndex I := by
  constructor
  · intro h
    let := h
    refine ⟨IsFiltered.nonempty, ⟨?_⟩⟩
    intro i j
    obtain ⟨k, f, g, _⟩ := IsFilteredOrEmpty.cocone_objs i j
    exact ⟨k, leOfHom f, leOfHom g⟩
  · rintro ⟨hn, hd⟩
    let := hn
    let := hd
    infer_instance

theorem cofiltered_op_of_directedIndex (h : DirectedIndex I) : IsCofiltered Iᵒᵖ := by
  let := (filtered_iff_directedIndex I).mpr h
  infer_instance

abbrev FilteredIndexCategory (J : Type*) [Category J] : Prop := IsFiltered J

abbrev CofilteredIndexCategory (J : Type*) [Category J] : Prop := IsCofiltered J

theorem cofiltered_iff_op_filtered (J : Type*) [Category J] :
    CofilteredIndexCategory J ↔ FilteredIndexCategory Jᵒᵖ :=
  (isFiltered_op_iff_isCofiltered J).symm

end ANNS.ChapterII
