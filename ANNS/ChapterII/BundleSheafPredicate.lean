module

public import ANNS.ChapterII.InternalHomLongExact

/-! # ANNS II.3.108. The sheaf of sections defined by a local regularity condition. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleSections

open Descent.Frame InternalHom
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S}
    {V : S → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]

structure Regular (B : Functions S) (V : S → Type)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] where
  good : (∀ x, V x) → S → Prop
  zero : ∀ x, good 0 x
  add : ∀ {f g x}, good f x → good g x → good (f + g) x
  smul : ∀ {a f x}, B.good a x → good f x → good (a • f) x

def value (B : Functions S) {U : Opens S} (x : U) : B.ring U →+* ℂ :=
  (Pi.evalRingHom (fun _ : U ↦ ℂ) x).comp (B.ring U).subtype

scoped instance fullModule (B : Functions S) (U : Opens S) (V : S → Type)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)] :
    Module (B.ring U) ((x : U) → V x.val) :=
  letI (x : U) : Module (B.ring U) (V x.val) := Module.compHom _ (value B x)
  inferInstanceAs (Module (B.ring U) ((x : U) → V x.val))

namespace Regular
variable (P : Regular B V)

def represents : TopCat.PrelocalPredicate V where
  pred {U} f := ∃ s : ∀ x, V x, ∀ x : U, P.good s x.val ∧ s x.val = f x
  res := by
    rintro U T i f ⟨s,h⟩
    exact ⟨s,fun x ↦ h (i x)⟩

def sections (U : Opens S) : Submodule (B.ring U) ((x : U) → V x.val) where
  carrier := {s | P.represents.sheafify.pred s}
  zero_mem' := TopCat.PrelocalPredicate.sheafifyOf (P := P.represents)
    ⟨0,fun x ↦ ⟨P.zero x.val,rfl⟩⟩
  add_mem' {a b} ha hb := P.represents.sheafify_inductionOn₂' P.represents P.represents
    (· + ·) (by
      rintro T D u v ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f+g,fun x ↦ ?_⟩
      obtain ⟨h,e⟩ := hf ⟨x.val,x.property.1⟩
      obtain ⟨k,d⟩ := hg ⟨x.val,x.property.2⟩
      exact ⟨P.add h k,congrArg₂ (· + ·) e d⟩) ha hb
  smul_mem' a s hs := B.represents.sheafify_inductionOn₂' P.represents P.represents
    (· • ·) (by
      rintro T D u v ⟨f,hf⟩ ⟨g,hg⟩
      refine ⟨f • g,fun x ↦ ?_⟩
      obtain ⟨h,e⟩ := hf ⟨x.val,x.property.1⟩
      obtain ⟨k,d⟩ := hg ⟨x.val,x.property.2⟩
      exact ⟨P.smul h k,congrArg₂ (· • ·) e d⟩) a.property hs

def sectionOf (f : ∀ x, V x) (h : ∀ x ∈ U, P.good f x) : P.sections U :=
  ⟨fun x ↦ f x.val,TopCat.PrelocalPredicate.sheafifyOf (P := P.represents)
    ⟨f,fun x ↦ ⟨h x.val x.property,rfl⟩⟩⟩

end Regular

end ANNS.ChapterII.Ringed.BundleSections
