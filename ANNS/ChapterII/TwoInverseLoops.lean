module

public import ANNS.ChapterII.LoopPaths
public import Mathlib.Data.Int.Basic
public import Mathlib.Algebra.Group.Basic

/-! # ANNS II.3.25. The presentation of the infinite cyclic category -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

namespace Loops

def signed : Bool → ℤ := fun b ↦ if b then 1 else -1

def inversePairs : HomRel (Paths (Vertex Bool)) :=
  fun _ _ p q ↦ ∃ a : Bool, p = letter a ≫ letter (!a) ∧ q = 𝟙 (pt Bool)

theorem inversePairs_finite : (pathEquations inversePairs).Finite := by
  let pair : Bool → PathEquation (Vertex Bool) :=
    fun b ↦ ⟨pt Bool,pt Bool,letter b ≫ letter (!b),𝟙 _⟩
  refine (Set.finite_range pair).subset ?_
  rintro ⟨x,y,p,q⟩ ⟨b,rfl,rfl⟩
  exact ⟨b,rfl⟩

abbrev project := Quotient.functor inversePairs

def generator : Aut (project.obj (pt Bool)) where
  asIso := {
    hom := project.map (letter true)
    inv := project.map (letter false)
    hom_inv_id := by
      rw [← project.map_comp, ← project.map_id]
      exact CategoryTheory.Quotient.sound inversePairs ⟨true,rfl,rfl⟩
    inv_hom_id := by
      rw [← project.map_comp, ← project.map_id]
      exact CategoryTheory.Quotient.sound inversePairs ⟨false,rfl,rfl⟩ }

theorem signed_letter (b : Bool) :
    project.map (letter b) = (Aut.toEnd (generator ^ signed b)).asHom := by
  cases b
  · change _ = (Aut.toEnd (generator ^ (-1 : ℤ))).asHom
    rw [zpow_neg_one]
    rfl
  · change _ = (Aut.toEnd (generator ^ (1 : ℤ))).asHom
    rw [zpow_one]
    rfl

/-- Every path in the quotient is the indicated integer power. -/
theorem signed_normal (p : Word Bool) :
    project.map p = (Aut.toEnd (generator ^ weight signed p)).asHom := by
  refine Paths.induction_fixed_source (a := pt Bool)
    (fun {_} q ↦ project.map q = (Aut.toEnd (generator ^ weight signed q)).asHom) ?_ ?_ p
  · rw [project.map_id, weight_id, zpow_zero, map_one]
    rfl
  · intro _ _ p a ih
    change project.map (p ≫ letter (α := Bool) a) =
      (Aut.toEnd (generator ^ weight signed (p ≫ letter (α := Bool) a))).asHom
    rw [project.map_comp, ih, signed_letter, weight_comp, weight_letter, zpow_add, map_mul]
    rfl

theorem signed_onto : Function.Surjective (weight signed) := by
  intro z
  cases z with
  | ofNat n => exact ⟨repetitions true n, by simp [weight_repetitions,signed]⟩
  | negSucc n => exact ⟨repetitions false (n + 1), by
      rw [weight_repetitions]
      simp [signed,Int.negSucc_eq]⟩

end Loops

open Loops

theorem example_3_25_integer : definition_3_24 (SingleObj (Multiplicative ℤ)) := by
  refine presentation signed _ inversePairs_finite signed_onto ?_ ?_
  · rintro p q ⟨b,rfl,rfl⟩
    rw [weight_comp, weight_letter, weight_letter, weight_id]
    cases b <;> decide
  · intro p q h
    exact (signed_normal p).trans (by rw [h, ← signed_normal])

theorem example_3_25_infinite :
    Infinite (SingleObj.star (Multiplicative ℤ) ⟶ SingleObj.star (Multiplicative ℤ)) :=
  inferInstanceAs (Infinite ℤ)

end ANNS.ChapterII
