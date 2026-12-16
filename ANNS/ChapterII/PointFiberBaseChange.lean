module

public import ANNS.ChapterII.PointFiberFunctor

/-! # ANNS II.3.98, II.3.107, II.3.110. Canonical base change along the evaluation homomorphism. -/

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

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S : LocRingSpC} (y : S.space) {M N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)

theorem germValue_surj : Function.Surjective (S.germValue y) := fun c ↦
  ⟨constantsGerm S y c,constantsGerm_apply S y c⟩

theorem germValue_kernel :
    RingHom.ker (S.germValue y) = IsLocalRing.maximalIdeal (S.space.presheaf.stalk y) := by
  ext a
  exact RingHom.mem_ker.trans (S.germValue_eq_zero y a)

abbrev scalarAlgebra := (S.germValue y).toAlgebra

variable (M) in
abbrev baseComplex :=
  letI := scalarAlgebra y
  ℂ ⊗[S.space.presheaf.stalk y] stalk M y

variable (M) in
def tensorLinear :
    letI := scalarAlgebra y
    fiber S y M ≃ₗ[ℂ] ℂ ⊗[S.space.presheaf.stalk y] stalk M y :=
  letI := scalarAlgebra y
  let e := baseEquiv (B := ℂ) _ (germValue_surj y) (germValue_kernel y) (stalk M y)
  { e.toAddEquiv with
    map_smul' := fun c z ↦ by
      change e (constantsGerm S y c • z) = c • e z
      rw [map_smul,← IsScalarTower.algebraMap_smul ℂ (constantsGerm S y c)]
      change S.germValue y (constantsGerm S y c) • e z = _
      rw [constantsGerm_apply] }

theorem tensorLinear_mk (z : stalk M y) :
    letI := scalarAlgebra y
    tensorLinear y M (Submodule.Quotient.mk z) =
      (1 : ℂ) ⊗ₜ[S.space.presheaf.stalk y] z := by
  let := scalarAlgebra y
  exact baseEquiv_one (B := ℂ) _ (germValue_surj y) (germValue_kernel y) (stalk M y) z

theorem tensorLinear_map (z : fiber S y M) :
    letI := scalarAlgebra y
    tensorLinear y N (fiberMap y g z) =
      (pointMap y g).lTensor ℂ (tensorLinear y M z) := by
  let := scalarAlgebra y
  obtain ⟨z,rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [fiberMap_mk,tensorLinear_mk,tensorLinear_mk,LinearMap.lTensor_tmul]

end ANNS.ChapterII.Ringed.PointFiber
