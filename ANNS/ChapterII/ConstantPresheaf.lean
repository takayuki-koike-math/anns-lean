module

public import ANNS.ChapterII.PresheafGluing
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Basic

/-! # ANNS II.3.54. Globally constant functions with the required empty-set value -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

namespace ConstantSections

variable {X : TopCat.{u}} (A : Type u) [AddCommGroup A]

def subgroup (U : Opens X) : AddSubgroup (U → A) where
  carrier := {f | ∀ x y : U, f x = f y}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' hf hg x y := congrArg₂ (· + ·) (hf x y) (hg x y)
  neg_mem' hf x y := congrArg Neg.neg (hf x y)

def restrict {U V : Opens X} (i : V ⟶ U) : subgroup A U →+ subgroup A V where
  toFun s := ⟨s.val ∘ i,fun x y ↦ s.property (i x) (i y)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def presheaf (X : TopCat.{u}) : X.Presheaf AddCommGrpCat.{u} where
  obj U := AddCommGrpCat.of (subgroup A U.unop)
  map i := AddCommGrpCat.ofHom (restrict A i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sectionOf (U : Opens X) (a : A) : subgroup A U :=
  ⟨fun _ ↦ a, fun _ _ ↦ rfl⟩

def evaluationAt {U : Opens X} (x : U) : subgroup A U ≃+ A where
  toFun s := s.val x
  invFun := sectionOf A U
  left_inv s := Subtype.ext (funext (fun y ↦ s.property x y))
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem empty_value : Subsingleton (subgroup A (⊥ : Opens X)) :=
  ⟨fun _ _ ↦ Subtype.ext (funext (fun x ↦ False.elim x.property))⟩

theorem restrict_constant {U V : Opens X} (h : V ≤ U) (a : A) :
    (presheaf A X).map (homOfLE h).op (sectionOf A U a) = sectionOf A V a := rfl

end ConstantSections

end ANNS.ChapterII
