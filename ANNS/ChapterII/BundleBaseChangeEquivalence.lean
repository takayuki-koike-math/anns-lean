module

public import ANNS.ChapterII.BundleBaseChangeIso
public import ANNS.ChapterII.BundleSheafLocal

/-! # ANNS II.3.99, II.3.103, II.3.108. Classify all maps out of a pullback by their action on local sections over the base. -/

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

open PointFiber (fiberMap evaluation pullbackLinear)
variable {g} (hp : Framed P) (hq : Framed Q)
  (a : (inverse (ringHom g)).obj P.sheaf ⟶ Q.sheaf)

set_option maxRecDepth 4096

theorem induced_admissible (hl : Local Q) : Admissible g P Q (induced hp hq a) := by
  intro s D hs x hx
  let u := P.sectionOf s hs
  let t := a.val.app (op (preimage (ringHom g) D)) (pullSection (ringHom g) P.sheaf D u)
  refine Regular.local_of_section hl t _ ?_ x hx
  intro z
  exact (induced_germ hp hq a u z).symm

theorem hom_induced (hl : Local Q) : (induced_admissible hp hq a hl).hom = a :=
  homExt hp hq _ a ((induced_admissible hp hq a hl).induced_hom hp hq)

variable (g) in
def homEquiv (hl : Local Q) :
    ((inverse (ringHom g)).obj P.sheaf ⟶ Q.sheaf) ≃ {b : FamilyOver g V W // Admissible g P Q b} where
  toFun c := ⟨induced hp hq c,induced_admissible hp hq c hl⟩
  invFun b := b.property.hom
  left_inv c := hom_induced hp hq c hl
  right_inv b := Subtype.ext (b.property.induced_hom hp hq)

end ANNS.ChapterII.Ringed.BundleBaseChange
