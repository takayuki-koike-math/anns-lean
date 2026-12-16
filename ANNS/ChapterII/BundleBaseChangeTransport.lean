module

public import ANNS.ChapterII.BundleBaseChangeNatural

/-! # ANNS II.3.99, II.3.103, II.3.108. Component formula for transporting a module map between pullbacks. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.BundleBaseChange

open Modules Descent Descent.Frame Twist.LocalCoordinates BundleSections
open InternalHom (space)
open PullbackStalk (preimage pullSection)
open scoped Classical
attribute [local instance] PointFiber.fiberModule
variable {S T : TopCat.{0}} {A : Functions S} {B : Functions T}
    (g : A.object ⟶ B.object) {U D : Opens T}
    {V : T → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module ℂ (V y)]
    {W : S → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular A W}

variable {g} {V' : T → Type} [∀ y, AddCommGroup (V' y)] [∀ y, Module ℂ (V' y)]
    {W' : S → Type} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℂ (W' x)]
    {P' : Regular B V'} {Q' : Regular A W'} {b : FamilyOver g V W} {c : FamilyOver g V' W'}
    (h : Admissible g P Q b) (k : Admissible g P' Q' c)
    (a : P.sheaf ⟶ P'.sheaf)

variable (hp : Framed P) (hp' : Framed P') (hq : Framed Q) (hq' : Framed Q')
    (hb : ∀ x, Function.Bijective (b x)) (hc : ∀ x, Function.Bijective (c x))

def transport : Q.sheaf ⟶ Q'.sheaf :=
  (h.iso hp hq hb).inv ≫ (inverse (ringHom g)).map a ≫ (k.iso hp' hq' hc).hom

theorem transport_comm :
    (inverse (ringHom g)).map a ≫ (k.iso hp' hq' hc).hom =
      (h.iso hp hq hb).hom ≫ transport h k a hp hp' hq hq' hb hc := by
  simp [transport]

theorem transport_apply (x : S) (v : V (base g x)) :
    hq.family (transport h k a hp hp' hq hq' hb hc) x (b x v) =
      c x (hp.family a (base g x) v) :=
  (natural_onlyIf h k a _ hp hq (transport_comm h k a hp hp' hq hq' hb hc) x v).symm

theorem transport_sections (s : sec P.sheaf U) :
    (transport h k a hp hp' hq hq' hb hc).val.app (op (preimage (ringHom g) U)) (h.lift s) =
      k.lift (a.val.app (op U) s) :=
  ((natural_iff h k a _).mp (transport_comm h k a hp hp' hq hq' hb hc) U s).symm

end ANNS.ChapterII.Ringed.BundleBaseChange
