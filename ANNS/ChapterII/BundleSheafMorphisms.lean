module

public import ANNS.ChapterII.BundleSheafBasis

/-! # ANNS II.3.108. Bundle maps preserving regular sections induce module sheaf morphisms. -/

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
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]

variable {P : Regular B V} {Q : Regular B W}
open scoped Classical

abbrev Family (V W : S → Type)
    [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)] :=
  ∀ x, V x →ₗ[ℂ] W x

def Compatible (P : Regular B V) (Q : Regular B W) (b : Family V W) : Prop :=
  ∀ ⦃T : Opens S⦄ (s : sec P.sheaf T), ∃ t : sec Q.sheaf T,
    ∀ x : T, Q.ev t x = b x.val (P.ev s x)

theorem compatible_of_good {b : Family V W} (h : ∀ f x, P.good f x →
    Q.good (fun y ↦ b y (f y)) x) : Compatible P Q b := by
  intro T s
  refine ⟨(show Q.sections T from ⟨fun x ↦ b x.val (P.ev s x),?_⟩),fun _ ↦ rfl⟩
  intro x
  obtain ⟨D,hD,k,f,hf⟩ := (show P.sections T from s).property x
  refine ⟨D,hD,k,fun z ↦ b z (f z),fun y ↦ ?_⟩
  exact ⟨h f y.val (hf y).1,congrArg (b y.val) (hf y).2⟩

namespace Compatible
variable {b : Family V W} (h : Compatible P Q b)

def onSections (T : Opens S) : sec P.sheaf T →ₗ[B.ring T] sec Q.sheaf T where
  toFun s := (h s).choose
  map_add' s t := by
    apply Q.ext
    intro x
    change Q.ev _ x = Q.ev _ x + Q.ev _ x
    rw [(h (s+t)).choose_spec x,(h s).choose_spec x,(h t).choose_spec x]
    exact map_add _ _ _
  map_smul' r s := by
    apply Q.ext
    intro x
    change Q.ev _ x = r.val x • Q.ev _ x
    rw [(h (r • s)).choose_spec x,(h s).choose_spec x]
    exact map_smul _ _ _

theorem onSections_apply (s : sec P.sheaf T) (x : T) :
    Q.ev (h.onSections T s) x = b x.val (P.ev s x) := (h s).choose_spec x

local instance (A : Regular B V) (T : (Opens S)ᵒᵖ) :
    Module ((Modules.ring (space B)).obj.obj T) (A.groups.obj T) :=
  inferInstanceAs (Module (B.ring T.unop) (A.sections T.unop))

def map : P.sheaf ⟶ Q.sheaf where
  val := {
    app T := ModuleCat.ofHom (h.onSections T.unop)
    naturality := by
      intro T D i
      ext s
      apply Q.ext
      intro x
      exact (h.onSections_apply (resM i.unop.le s) x).trans
        (h.onSections_apply s ⟨x.val,i.unop.le x.property⟩).symm }

theorem map_apply (s : sec P.sheaf T) (x : T) :
    Q.ev (h.map.val.app (op T) s) x = b x.val (P.ev s x) := (h s).choose_spec x

end Compatible

end ANNS.ChapterII.Ringed.BundleSections
