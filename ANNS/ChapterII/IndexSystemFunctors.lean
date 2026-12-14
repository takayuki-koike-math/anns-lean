module

public import ANNS.ChapterII.DirectedIndices

/-! # ANNS II.3.19: transition systems are actual functors

The displayed identity and transition laws construct the actual covariant
or contravariant functor on the original order. No directedness is needed
for these constructions; directedness is used for their limits later.
-/

@[expose] public section
noncomputable section
open CategoryTheory Opposite

namespace ANNS.ChapterII

universe u v w
variable (I : Type u) [Preorder I] (C : Type v) [Category.{w} C]

abbrev InductiveSystem := I ⥤ C
abbrev ProjectiveSystem := Iᵒᵖ ⥤ C

def inductiveSystemOfTransitions (X : I → C)
    (α : ∀ i j, i ≤ j → (X i ⟶ X j))
    (hid : ∀ i, α i i le_rfl = 𝟙 (X i))
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      α i k (hij.trans hjk) = α i j hij ≫ α j k hjk) : InductiveSystem I C where
  obj := X
  map {i j} f := α i j (leOfHom f)
  map_id i := hid i
  map_comp f g := hcomp _ _ _ (leOfHom f) (leOfHom g)

def projectiveSystemOfTransitions (X : I → C)
    (ρ : ∀ i j, i ≤ j → (X j ⟶ X i))
    (hid : ∀ i, ρ i i le_rfl = 𝟙 (X i))
    (hcomp : ∀ i j k (hij : i ≤ j) (hjk : j ≤ k),
      ρ i k (hij.trans hjk) = ρ j k hjk ≫ ρ i j hij) : ProjectiveSystem I C where
  obj i := X i.unop
  map {i j} f := ρ j.unop i.unop (leOfHom f.unop)
  map_id i := hid i.unop
  map_comp f g := hcomp _ _ _ (leOfHom g.unop) (leOfHom f.unop)

def inductiveTransition (F : InductiveSystem I C) {i j : I} (h : i ≤ j) :
    F.obj i ⟶ F.obj j := F.map (homOfLE h)

theorem inductiveTransition_id (F : InductiveSystem I C) (i : I) :
    inductiveTransition I C F (le_rfl : i ≤ i) = 𝟙 (F.obj i) := F.map_id i

theorem inductiveTransition_comp (F : InductiveSystem I C) {i j k : I}
    (hij : i ≤ j) (hjk : j ≤ k) :
    inductiveTransition I C F (hij.trans hjk) =
      inductiveTransition I C F hij ≫ inductiveTransition I C F hjk :=
  F.map_comp (homOfLE hij) (homOfLE hjk)

def projectiveTransition (F : ProjectiveSystem I C) {i j : I} (h : i ≤ j) :
    F.obj (op j) ⟶ F.obj (op i) := F.map (homOfLE h).op

theorem projectiveTransition_id (F : ProjectiveSystem I C) (i : I) :
    projectiveTransition I C F (le_rfl : i ≤ i) = 𝟙 (F.obj (op i)) := F.map_id (op i)

theorem projectiveTransition_comp (F : ProjectiveSystem I C) {i j k : I}
    (hij : i ≤ j) (hjk : j ≤ k) :
    projectiveTransition I C F (hij.trans hjk) =
      projectiveTransition I C F hjk ≫ projectiveTransition I C F hij :=
  F.map_comp (homOfLE hjk).op (homOfLE hij).op

end ANNS.ChapterII
