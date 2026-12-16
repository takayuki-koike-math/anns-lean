module

public import ANNS.ChapterII.ConstantPresheaf
public import Mathlib.Topology.Sheaves.LocalPredicate

/-! # ANNS II.3.54. Two incompatible values on disjoint open sets -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open ConstantSections

variable {X : TopCat.{u}} {A : Type u} [AddCommGroup A]

theorem constant_agree_empty {U V : Opens X} (hd : Disjoint U V) (a b : A) :
    sectionOf A (U ⊓ V) a = sectionOf A (U ⊓ V) b := by
  rw [disjoint_iff.mp hd]
  exact (empty_value A).elim _ _

theorem example_3_54 (a : A) (ha : a ≠ 0) (U V : Opens X) (hd : Disjoint U V)
    (x : U) (y : V) : ¬ (presheaf A X).IsSheaf := by
  intro H
  let cover : Bool → Opens X := fun b ↦ if b then V else U
  let value : Bool → A := fun b ↦ if b then a else 0
  let s : ∀ b, subgroup A (cover b) := fun b ↦ sectionOf A _ (value b)
  have hc : (presheaf A X).IsCompatible cover s := by
    intro i j
    change sectionOf A (cover i ⊓ cover j) (value i) = sectionOf A _ (value j)
    cases i <;> cases j
    · rfl
    · exact constant_agree_empty hd _ _
    · exact constant_agree_empty hd.symm _ _
    · rfl
  obtain ⟨t,ht,_⟩ := H.isSheafUniqueGluing cover s hc
  let z : subgroup A (iSup cover) := t
  have hv (b : Bool) (w : cover b) : z.val ((Opens.leSupr cover b) w) = value b :=
    congrArg (fun f : subgroup A (cover b) ↦ f.val w) (ht b)
  exact ha ((hv true y).symm.trans ((z.property _ _).trans (hv false x)))

/-- Sheafifying the condition "constant" means being constant in a neighborhood
of every point. -/
def locallyConstantPredicate (X : TopCat.{u}) (A : Type u) :
    TopCat.LocalPredicate (fun _ : X ↦ A) :=
  TopCat.PrelocalPredicate.sheafify
    { pred := fun {U} f ↦ ∀ x y : U, f x = f y
      res := fun i _ h x y ↦ h (i x) (i y) }

def example_3_54_local (X : TopCat.{u}) (A : Type u) : X.Sheaf (Type u) :=
  TopCat.subsheafToTypes (locallyConstantPredicate X A)

omit [AddCommGroup A] in
theorem example_3_54_sections (U : Opens X) (f : U → A) :
    (locallyConstantPredicate X A).pred f ↔
      ∀ x : U, ∃ (W : Opens X) (_ : x.val ∈ W) (j : W ⟶ U), ∀ y z : W, f (j y) = f (j z) :=
  Iff.rfl

end ANNS.ChapterII
