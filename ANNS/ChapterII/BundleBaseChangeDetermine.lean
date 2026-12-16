module

public import ANNS.ChapterII.BundleBaseChangeFibers
public import ANNS.ChapterII.BundleBaseChangeHom

/-! # ANNS II.3.99, II.3.103, II.3.108. The induced map over the base determines the module morphism uniquely. -/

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

theorem homExt (c : (inverse (ringHom g)).obj P.sheaf ⟶ Q.sheaf)
    (he : induced hp hq a = induced hp hq c) : a = c := by
  apply (Modules.homEquiv (ringHom g) P.sheaf Q.sheaf).injective
  rw [Modules.homEquiv,Adjunction.homEquiv_unit,Adjunction.homEquiv_unit]
  ext U s
  apply Q.ext
  intro x
  exact (induced_germ hp hq a s x).symm.trans
    ((congrArg (fun r : FamilyOver g V W ↦ r x.val (P.ev s ⟨base g x.val,x.property⟩)) he).trans
      (induced_germ hp hq c s x))

namespace Admissible
variable {b : FamilyOver g V W} (h : Admissible g P Q b)

theorem induced_hom : induced hp hq h.hom = b := by
  funext x
  apply LinearMap.ext
  intro v
  obtain ⟨U,hu,s,hv⟩ := hp.enough (base g x) v
  rw [← hv]
  exact (induced_germ hp hq h.hom s ⟨x,hu⟩).trans (h.hom_eval s ⟨x,hu⟩)

end Admissible

end ANNS.ChapterII.Ringed.BundleBaseChange
