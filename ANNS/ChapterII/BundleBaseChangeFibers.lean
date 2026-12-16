module

public import ANNS.ChapterII.BundleBaseChangeSections

/-! # ANNS II.3.99, II.3.103, II.3.108. Recover the map over the base from the induced maps of residue fibers. -/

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

def induced : FamilyOver g V W := fun x ↦
  (evaluation hq x).toLinearMap.comp
    ((fiberMap (S := A.object) x a).comp
      ((pullbackLinear g x P.sheaf).toLinearMap.comp (evaluation hp (base g x)).symm.toLinearMap))

set_option maxRecDepth 4096 in
theorem induced_germ (s : sec P.sheaf U) (x : preimage (ringHom g) U) :
    induced hp hq a x.val (P.ev s ⟨base g x.val,x.property⟩) =
      Q.ev (a.val.app (op (preimage (ringHom g) U)) (pullSection (ringHom g) P.sheaf U s)) x := by
  let y := base g x.val
  let v := PointFiber.sectionClass P (D := U) ⟨y,x.property⟩ s
  have hh : (evaluation hp y).symm (P.ev s ⟨y,x.property⟩) = v :=
    (evaluation hp y).symm_apply_eq.mpr (PointFiber.evaluation_section hp ⟨y,x.property⟩ s).symm
  let t := pullSection (ringHom g) P.sheaf U s
  change evaluation hq x.val (fiberMap (S := A.object) x.val a
    (pullbackLinear g x.val P.sheaf ((evaluation hp y).symm (P.ev s ⟨y,x.property⟩)))) = _
  have he := PointFiber.pullbackLinear_germ g x.val (M := P.sheaf) x.property s
  rw [hh]
  refine (congrArg (fun u ↦ evaluation hq x.val (fiberMap (S := A.object) x.val a u)) he).trans ?_
  refine (congrArg (evaluation hq x.val) (PointFiber.fiberMap_germ (S := A.object) x.val a
    x.property t)).trans ?_
  exact PointFiber.evaluation_section hq x (a.val.app (op _) t)

end ANNS.ChapterII.Ringed.BundleBaseChange
