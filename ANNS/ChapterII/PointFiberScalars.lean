module

public import ANNS.ChapterII.PointFiberReduction

/-! # ANNS II.3.98, II.3.107, II.3.110. Compatibility with the scalar homomorphism on stalks. -/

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

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates PullbackStalk
open scoped TensorProduct
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y) (x : X) {U : Opens Y} {V : Opens X}

variable [Subsingleton X] (M : Modules.Mod Y)
  (I : Ideal (Y.presheaf.stalk (atBase f x))) (hs : Function.Surjective (PullbackStalk.sharp f x))
  (hk : RingHom.ker (PullbackStalk.sharp f x) = I)

omit [Subsingleton X] in
theorem linearEquiv_one_smul (a : Y.presheaf.stalk (atBase f x)) (z : stalk M (atBase f x)) :
    linearEquiv f x M (pure f x M 1 (a • z)) =
      PullbackStalk.sharp f x a • linearEquiv f x M (pure f x M 1 z) := by
  let := algebra f x
  rw [← map_smul]
  apply congrArg (linearEquiv f x M)
  change (1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] (a • z) =
    PullbackStalk.sharp f x a •
      ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] z)
  rw [← TensorProduct.smul_tmul,TensorProduct.smul_tmul',Algebra.smul_def,smul_eq_mul]
  rfl

theorem quotientEquiv_smul (a : Y.presheaf.stalk (atBase f x)) (b : R X ⊤)
    (hab : PullbackStalk.sharp f x a = globalScalar x b) (z : reduction f x M I) :
    quotientEquiv f x M I hs hk (a • z) = b • quotientEquiv f x M I hs hk z := by
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  apply (globalGerm x _).injective
  rw [← Submodule.Quotient.mk_smul,quotientEquiv_mk,globalGerm_smul,quotientEquiv_mk,
    linearEquiv_one_smul,hab]

end ANNS.ChapterII.Ringed.PointFiber
