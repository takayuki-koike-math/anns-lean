module

public import ANNS.ChapterII.PullbackStalkGerm
public import ANNSUedaBridge.FormalIVScalarQuotient

/-! # ANNS IV.2.16. The canonical map of stalks under a change of scalars -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII.Ringed

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option Elab.async false


namespace PullUnit
open PullbackStalk Modules Descent.Twist.LocalCoordinates
open scoped TensorProduct

variable {X Y : RingedSpace.{0}} (f : X ⟶ Y) (x : X) (M : Modules.Mod Y)

def unit : stalk M (atBase f x) →+ stalk ((inverse f).obj M) x :=
  let := PullbackStalk.algebra f x
  (linearEquiv f x M).toAddEquiv.toAddMonoidHom.comp
    (TensorProduct.mk (Y.presheaf.stalk (atBase f x)) (X.presheaf.stalk x)
      (stalk M (atBase f x)) 1).toAddMonoidHom

theorem unit_apply (z : stalk M (atBase f x)) :
    unit f x M z = linearEquiv f x M (PullbackStalk.pure f x M 1 z) := rfl

theorem unit_onto (h : Surjective (sharp f x)) : Surjective (unit f x M) := by
  let := PullbackStalk.algebra f x
  have e : Surjective (algebraMap (Y.presheaf.stalk (atBase f x)) (X.presheaf.stalk x)) := h
  exact (linearEquiv f x M).surjective.comp (Scalar.unit_onto (M := stalk M (atBase f x)) e)

theorem unit_zero (h : Surjective (sharp f x)) (z : stalk M (atBase f x)) :
    unit f x M z = 0 ↔ z ∈ RingHom.ker (sharp f x) •
      (⊤ : Submodule (Y.presheaf.stalk (atBase f x)) (stalk M (atBase f x))) := by
  let := PullbackStalk.algebra f x
  have e : Surjective (algebraMap (Y.presheaf.stalk (atBase f x)) (X.presheaf.stalk x)) := h
  exact (linearEquiv f x M).map_eq_zero_iff.trans (Scalar.unit_zero e z)

theorem unit_smul (a : Y.presheaf.stalk (atBase f x)) (z : stalk M (atBase f x)) :
    unit f x M (a • z) = sharp f x a • unit f x M z := by
  let := PullbackStalk.algebra f x
  rw [unit_apply,unit_apply,← map_smul]
  apply congrArg (linearEquiv f x M)
  let A := Y.presheaf.stalk (atBase f x)
  change (1 : X.presheaf.stalk x) ⊗ₜ[A] (a • z) =
    sharp f x a • ((1 : X.presheaf.stalk x) ⊗ₜ[A] z)
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one,← TensorProduct.smul_tmul]
  rw [Algebra.smul_def,mul_one]
  rfl

end PullUnit

end ANNS.ChapterIV.SteinLimit
