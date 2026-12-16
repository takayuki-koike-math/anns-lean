module

public import ANNS.ChapterII.PointFiberBundle

/-! # ANNS II.3.98, II.3.107, II.3.110. Evaluation is natural for every map of section sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame Twist.LocalCoordinates BundleSections
open scoped Classical
variable {T : TopCat.{0}} {B : Functions T} {U D : Opens T}
    {V : T → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    {W : T → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    {P : Regular B V} {Q : Regular B W}
attribute [local instance] fiberModule

variable (hp : Framed P) (hq : Framed Q) (a : P.sheaf ⟶ Q.sheaf) (x : T)

set_option maxRecDepth 4096 in
theorem evaluation_map (z : fiber B.object x P.sheaf) :
    evaluation hq x (fiberMap (S := B.object) x a z) = hp.family a x (evaluation hp x z) := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨D,_,hd,s,rfl⟩ := rep (M := P.sheaf)
    (show x ∈ (⊤ : Opens T) from True.intro) z
  refine (congrArg (evaluation hq x) (fiberMap_germ (S := B.object) (M := P.sheaf) (N := Q.sheaf) x a hd s)).trans ?_
  exact (evaluation_germ hq hd (a.val.app (op D) s)).trans
    ((hp.family_apply a s ⟨x,hd⟩).trans (congrArg (hp.family a x) (evaluation_germ hp hd s).symm))

def pullbackEvaluation :
    letI := onPoint (ofPoint (S := B.object) x) P.sheaf
    sec ((inverse (objRing (ofPoint (S := B.object) x))).obj P.sheaf) ⊤ ≃ₗ[ℂ] V x :=
  letI := onPoint (ofPoint (S := B.object) x) P.sheaf
  (fiberLinearEquiv (ofPoint (S := B.object) x) P.sheaf).symm.trans (evaluation hp x)

theorem pullbackEvaluation_apply (hd : x ∈ D) (s : sec P.sheaf D) :
    pullbackEvaluation hp x (resM (point_le (ofPoint (S := B.object) x) hd)
      (PullbackStalk.pullSection (objRing (ofPoint (S := B.object) x)) P.sheaf D s)) =
        P.ev s ⟨x,hd⟩ := by
  let f := ofPoint (S := B.object) x
  rw [← fiberEquiv_germ f P.sheaf hd s]
  change evaluation hp x ((fiberEquiv f P.sheaf).symm (fiberEquiv f P.sheaf _)) = _
  rw [AddEquiv.symm_apply_apply]
  exact evaluation_germ hp hd s

/-- The residue class of a local section of a bundle, using its actual base type. -/
abbrev sectionClass (P : Regular B V) (y : D) (s : sec P.sheaf D) : fiber B.object y.val P.sheaf :=
  Submodule.Quotient.mk (germ P.sheaf y.property s)

theorem evaluation_section (y : D) (s : sec P.sheaf D) :
    evaluation hp y.val (sectionClass P y s) = P.ev s y :=
  evaluation_germ hp y.property s

end ANNS.ChapterII.Ringed.PointFiber
