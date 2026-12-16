module

public import ANNS.ChapterII.FiniteCompositionTable
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.Algebra.Group.TypeTags.Basic

/-! # ANNS II.3.25. Word evaluation and the free loop -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace ANNS.ChapterII

namespace Loops

/-- The quiver with one vertex and one edge per letter. -/
structure Vertex (α : Type) where

instance (α : Type) : Unique (Vertex α) where
  default := ⟨⟩
  uniq _ := rfl

instance (α : Type) : Quiver.{0} (Vertex α) where
  Hom _ _ := α

instance (α : Type) [Finite α] (x y : Vertex α) : Finite (x ⟶ y) := inferInstanceAs (Finite α)

abbrev pt (α : Type) : Paths (Vertex α) := (Paths.of _).obj (default : Vertex α)
abbrev Word (α : Type) := pt α ⟶ pt α

variable {α A : Type} [AddCommMonoid A]

def letter (a : α) : Word α := (Paths.of _).map (X := default) (Y := default) a

def labels (v : α → A) : Vertex α ⥤q SingleObj (Multiplicative A) where
  obj _ := SingleObj.star _
  map a := Multiplicative.ofAdd (v a)

def eval (v : α → A) : Paths (Vertex α) ⥤ SingleObj (Multiplicative A) :=
  Paths.lift (labels v)

def weight (v : α → A) (p : Word α) : A := Multiplicative.toAdd ((eval v).map p)

theorem weight_id (v : α → A) : weight v (𝟙 (pt α)) = 0 := rfl

theorem weight_letter (v : α → A) (a : α) : weight v (letter a) = v a :=
  congrArg Multiplicative.toAdd (Paths.lift_toPath (labels v) (X := default) (Y := default) a)

theorem weight_comp (v : α → A) (p q : Word α) :
    weight v (p ≫ q) = weight v q + weight v p :=
  congrArg Multiplicative.toAdd ((eval v).map_comp p q)

theorem presentation [Finite α] (v : α → A) (r : HomRel (Paths (Vertex α)))
    (hr : (pathEquations r).Finite) (onto : Function.Surjective (weight v))
    (hs : ∀ p q : Word α, r p q → weight v p = weight v q)
    (hc : ∀ p q : Word α, weight v p = weight v q →
      (Quotient.functor r).map p = (Quotient.functor r).map q) :
    definition_3_24 (SingleObj (Multiplicative A)) := by
  refine finitePresentation_of_paths r hr (eval v)
    ⟨fun _ _ _ ↦ rfl, fun x ↦ ⟨pt α,Subsingleton.elim _ _⟩⟩ ?_ ?_ ?_
  · intro _ _ f
    obtain ⟨p,hp⟩ := onto (Multiplicative.toAdd f)
    exact ⟨p,congrArg Multiplicative.ofAdd hp⟩
  · exact fun _ _ p q h ↦ congrArg Multiplicative.ofAdd (hs p q h)
  · exact fun p q h ↦ hc p q (congrArg Multiplicative.toAdd h)

def repetitions (a : α) : ℕ → Word α
  | 0 => 𝟙 (pt α)
  | n+1 => repetitions a n ≫ letter a

theorem weight_repetitions (v : α → A) (a : α) (n : ℕ) :
    weight v (repetitions a n) = n • v a := by
  induction n with
  | zero => rw [repetitions,weight_id,zero_nsmul]
  | succ n ih =>
    rw [repetitions,weight_comp,weight_letter,ih,add_comm,add_nsmul,one_nsmul]

def emptyRelation (V : Type) [Quiver.{0} V] : HomRel (Paths V) := fun _ _ _ _ ↦ False

theorem empty_finite (V : Type) [Quiver.{0} V] :
    (pathEquations (emptyRelation V)).Finite :=
  Set.finite_empty.subset (fun _ h ↦ False.elim h)

def ones : Unit → ℕ := fun _ ↦ 1

theorem free_normal (p : Word Unit) : p = repetitions () (weight ones p) := by
  refine Paths.induction_fixed_source (a := pt Unit)
    (fun {_} q ↦ q = repetitions () (weight ones q)) rfl ?_ p
  · intro _ _ p a ih
    change p ≫ letter () = repetitions () (weight ones (p ≫ letter ()))
    rw [weight_comp, weight_letter, add_comm]
    exact congrArg (fun q ↦ q ≫ letter ()) ih

end Loops

open Loops

theorem example_3_25_nat : definition_3_24 (SingleObj (Multiplicative ℕ)) := by
  refine presentation ones _ (empty_finite _) ?_ (fun _ _ h ↦ False.elim h) ?_
  · intro n
    exact ⟨repetitions () n, by simp [weight_repetitions,ones]⟩
  · intro p q h
    exact congrArg _ ((free_normal p).trans (by rw [h, ← free_normal]))

end ANNS.ChapterII
