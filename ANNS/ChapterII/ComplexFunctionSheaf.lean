module

public import Mathlib.Topology.Sheaves.LocalPredicate
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Category.Ring.Limits
public import ANNS.ChapterII.ScalarEndomorphism

/-! # ANNS II.3.64. Ring sheaves of complex functions satisfying local regularity -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

structure FunctionRegularity (X : TopCat.{u}) where
  good : (X → ℂ) → X → Prop
  zero : ∀ x, good (fun _ ↦ 0) x
  one : ∀ x, good (fun _ ↦ 1) x
  add : ∀ {f g x}, good f x → good g x → good (f + g) x
  mul : ∀ {f g x}, good f x → good g x → good (f * g) x
  neg : ∀ {f x}, good f x → good (-f) x

namespace FunctionRegularity
variable {X : TopCat.{u}} (P : FunctionRegularity X)

def represents : TopCat.PrelocalPredicate (fun _ : X ↦ ℂ) where
  pred {U} f := ∃ g : X → ℂ, ∀ x : U, P.good g x.val ∧ g x.val = f x
  res := by
    rintro U V i f ⟨g,h⟩
    exact ⟨g,fun x ↦ h (i x)⟩

theorem constant_mem (U : Opens X) (c : ℂ) (h : ∀ x, P.good (fun _ ↦ c) x) :
    P.represents.sheafify.pred (fun _ : U ↦ c) :=
  TopCat.PrelocalPredicate.sheafifyOf ⟨fun _ ↦ c,fun x ↦ ⟨h x.val,rfl⟩⟩

def ring (U : Opens X) : Subring (U → ℂ) where
  carrier := {f | P.represents.sheafify.pred f}
  zero_mem' := P.constant_mem U 0 P.zero
  one_mem' := P.constant_mem U 1 P.one
  add_mem' {a b} ha hb := P.represents.sheafify_inductionOn₂' P.represents P.represents
    (· + ·) (by
      rintro V W u v ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f+g,fun x ↦ ?_⟩
      obtain ⟨h,e⟩ := hf ⟨x.val,x.property.1⟩
      obtain ⟨k,d⟩ := hg ⟨x.val,x.property.2⟩
      exact ⟨P.add h k,congrArg₂ (· + ·) e d⟩) ha hb
  mul_mem' {a b} ha hb := P.represents.sheafify_inductionOn₂' P.represents P.represents
    (· * ·) (by
      rintro V W u v ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f*g,fun x ↦ ?_⟩
      obtain ⟨h,e⟩ := hf ⟨x.val,x.property.1⟩
      obtain ⟨k,d⟩ := hg ⟨x.val,x.property.2⟩
      exact ⟨P.mul h k,congrArg₂ (· * ·) e d⟩) ha hb
  neg_mem' {a} ha := P.represents.sheafify_inductionOn' Neg.neg (by
    rintro V u ⟨f,h⟩
    exact ⟨-f,fun x ↦ ⟨P.neg (h x).1,congrArg Neg.neg (h x).2⟩⟩) ha

def restrict {U V : Opens X} (i : V ⟶ U) : P.ring U →+* P.ring V where
  toFun f := ⟨f.val ∘ i,P.represents.sheafify.res i f.val f.property⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def presheaf : X.Presheaf RingCat.{u} where
  obj U := RingCat.of (P.ring U.unop)
  map i := RingCat.ofHom (P.restrict i.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

def sheaf : X.Sheaf RingCat.{u} :=
  ⟨P.presheaf,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (forget RingCat.{u}) P.presheaf).mpr
    (TopCat.subpresheafToTypes.isSheaf P.represents.sheafify)⟩

def sectionOf (f : X → ℂ) (hf : ∀ x, P.good f x) : P.ring ⊤ :=
  ⟨fun x ↦ f x.val,TopCat.PrelocalPredicate.sheafifyOf (P := P.represents)
    ⟨f,fun x ↦ ⟨hf x.val,rfl⟩⟩⟩

theorem central (a : P.ring ⊤) : SheafModules.Central P.sheaf a := by
  intro U r
  exact mul_comm (P.restrict (homOfLE (le_top : U ≤ ⊤)) a) r

end FunctionRegularity

end ANNS.ChapterII
