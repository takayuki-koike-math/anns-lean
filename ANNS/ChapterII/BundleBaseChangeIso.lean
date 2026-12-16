module

public import ANNS.ChapterII.BundleBaseChangeDetermine
public import ANNS.ChapterII.BundleBaseChangeCriterion

/-! # ANNS II.3.99, II.3.103, II.3.108. Isomorphism with a target bundle via an invertible family of fiber maps. -/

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

variable {g} {b : FamilyOver g V W}

namespace Admissible
variable (h : Admissible g P Q b)
variable (hp : Framed P) (hq : Framed Q)

include hp hq in
theorem isIso_iff :
    IsIso h.hom ↔ ∀ x : S, Function.Bijective (b x) := by
  rw [BundleBaseChange.iso_iff hp hq,h.induced_hom]

include hp hq in
theorem isEpi_iff :
    Epi h.hom ↔ ∀ x : S, Function.Surjective (b x) := by
  rw [BundleBaseChange.epi_iff hp hq,h.induced_hom]

def iso (hb : ∀ x : S, Function.Bijective (b x)) :
    (inverse (ringHom g)).obj P.sheaf ≅ Q.sheaf :=
  letI := (h.isIso_iff hp hq).mpr hb
  asIso h.hom

theorem iso_eval (hb : ∀ x : S, Function.Bijective (b x)) (s : sec P.sheaf U)
    (x : preimage (ringHom g) U) :
    Q.ev ((h.iso hp hq hb).hom.val.app (op (preimage (ringHom g) U))
      (pullSection (ringHom g) P.sheaf U s)) x =
      b x.val (P.ev s ⟨base g x.val,x.property⟩) :=
  h.hom_eval s x

end Admissible

end ANNS.ChapterII.Ringed.BundleBaseChange
