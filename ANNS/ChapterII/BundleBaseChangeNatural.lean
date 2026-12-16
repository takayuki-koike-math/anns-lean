module

public import ANNS.ChapterII.BundleBaseChangeEquivalence

/-! # ANNS II.3.99, II.3.103, II.3.108. Naturality of the comparison under maps of the two bundles. -/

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
    (a : P.sheaf ⟶ P'.sheaf) (d : Q.sheaf ⟶ Q'.sheaf)

theorem natural_iff :
    (inverse (ringHom g)).map a ≫ k.hom = h.hom ≫ d ↔
      ∀ (U : Opens T) (s : sec P.sheaf U),
        k.lift (a.val.app (op U) s) = d.val.app (op (preimage (ringHom g) U)) (h.lift s) := by
  rw [← (Modules.homEquiv (ringHom g) P.sheaf Q'.sheaf).injective.eq_iff,
    Modules.homEquiv,Adjunction.homEquiv_naturality_left,Adjunction.homEquiv_naturality_right,
    Adjunction.homEquiv_unit,Adjunction.homEquiv_unit,k.adjoint,h.adjoint]
  constructor
  · intro e U s
    exact congrArg (fun l : P.sheaf ⟶ (direct (ringHom g)).obj Q'.sheaf ↦ l.val.app (op U) s) e
  · intro e
    ext U s
    exact e U.unop s

theorem natural (hp : Framed P) (hq : Framed Q)
    (e : ∀ (x : S) (v : V (base g x)),
      c x (hp.family a (base g x) v) = hq.family d x (b x v)) :
    (inverse (ringHom g)).map a ≫ k.hom = h.hom ≫ d := by
  apply (natural_iff h k a d).mpr
  intro U s
  apply Q'.ext
  intro x
  rw [k.lift_apply,hq.family_apply,h.lift_apply,hp.family_apply]
  exact e x.val _

theorem natural_onlyIf (hp : Framed P) (hq : Framed Q)
    (he : (inverse (ringHom g)).map a ≫ k.hom = h.hom ≫ d)
    (x : S) (v : V (base g x)) :
    c x (hp.family a (base g x) v) = hq.family d x (b x v) := by
  obtain ⟨U,hu,s,rfl⟩ := hp.enough (base g x) v
  have hh := congrArg (fun t ↦ Q'.ev t ⟨x,hu⟩) ((natural_iff h k a d).mp he U s)
  rw [k.lift_apply,hq.family_apply,h.lift_apply,hp.family_apply] at hh
  exact hh

end ANNS.ChapterII.Ringed.BundleBaseChange
