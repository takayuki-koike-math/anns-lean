module

public import ANNS.ChapterII.FinitePresentations

/-! # ANNS II.3.25. All paths of the one-arrow quiver -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

namespace OneArrow

inductive Vertex
  | left
  | right

open Vertex

inductive Step : Vertex → Vertex → Type
  | edge : Step left right

instance : Quiver.{0} Vertex where
  Hom := Step

abbrev L := (Paths.of Vertex).obj left
abbrev R := (Paths.of Vertex).obj right
def arrow : L ⟶ R := (Paths.of Vertex).map Step.edge

theorem two_objects (x : Paths Vertex) : x = L ∨ x = R := by
  cases (show Vertex from x) <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem into_left {x : Vertex} (p : Quiver.Path x left) : x = left := by
  cases p with
  | nil => rfl
  | cons _ e => cases e

theorem left_id (p : L ⟶ L) : p = 𝟙 L := by
  cases p with
  | nil => rfl
  | cons _ e => cases e

theorem right_id (p : R ⟶ R) : p = 𝟙 R := by
  cases p with
  | nil => rfl
  | cons q e =>
    cases e
    cases into_left q

theorem unique_arrow (p : L ⟶ R) : p = arrow := by
  cases p with
  | cons q e =>
    cases e
    exact congrArg (fun s : Quiver.Path left left ↦ s.cons Step.edge) (left_id q)

theorem no_reverse : IsEmpty (R ⟶ L) :=
  ⟨fun p ↦ by cases into_left p⟩

end OneArrow

open OneArrow

theorem example_3_25_arrow : L ≠ R ∧ Nonempty (Unique (L ⟶ R)) ∧ IsEmpty (R ⟶ L) ∧
    (∀ p : L ⟶ L, p = 𝟙 L) ∧ ∀ p : R ⟶ R, p = 𝟙 R :=
  ⟨(by intro h; cases h), ⟨⟨⟨arrow⟩, unique_arrow⟩⟩, no_reverse, left_id, right_id⟩

end ANNS.ChapterII
