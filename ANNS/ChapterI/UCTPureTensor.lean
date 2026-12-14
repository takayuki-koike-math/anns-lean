module

public import ANNS.ChapterI.UCTBaseChange
public import ANNS.ChapterI.IntegralOrdinaryCoefficientMaps

/-! # I.7.22(ii) on cocycles and pure tensors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Function CategoryTheory CategoryTheory.Abelian
open scoped TensorProduct
universe u v w

namespace ANNS.AlgebraicTopology

open UniversalCoefficients ChainCohomology
variable (X : Type) [TopologicalSpace X] (G : Type*) [AddCommGroup G]
    [DivisibleBy G ℤ] [Module.IsTorsionFree ℤ G]

open Integral.SimplicialCochains

abbrev simplices := TopCat.toSSet.obj (TopCat.of X)

def fromInteger (g : G) : ℤ →ₗ[ℤ] G := (LinearMap.id : ℤ →ₗ[ℤ] ℤ).smulRight g

theorem baseChange_evaluation (q : ℕ) [Module.Finite ℤ (IntegralSingularHomology X q)]
    (hf : ∀ i, i + 1 = q → Module.Finite ℤ (IntegralSingularHomology X i))
    (x : SingularCohomology X ℤ q) (g : G) (z : IntegralSingularHomology X q) :
    singularCohomologyDivisibleEquiv X G q (baseChange X G q hf (x ⊗ₜ[ℤ] g)) z =
      evalSingular X ℤ q x z • g := by
  change singularCohomologyDivisibleEquiv X G q
    ((singularCohomologyDivisibleEquiv X G q).symm
      ((mini_exercise_7_22_i X G q) ((evalSingular X ℤ q x) ⊗ₜ[ℤ] g))) z = _
  rw [LinearEquiv.apply_symm_apply]
  exact TorsionFreeHom.dualTensorHomEquiv_tmul _ _ _

/-- The isomorphism on a pure tensor is the cochain coefficient map, with no
choice of a splitting for the universal coefficient sequence. -/
theorem baseChange_tmul (q : ℕ) [Module.Finite ℤ (IntegralSingularHomology X q)]
    (hf : ∀ i, i + 1 = q → Module.Finite ℤ (IntegralSingularHomology X i))
    (x : SingularCohomology X ℤ q) (g : G) :
    baseChange X G q hf (x ⊗ₜ[ℤ] g) =
      ordinaryCoefficientMap (simplices X) (fromInteger G g) q x := by
  apply (singularCohomologyDivisibleEquiv X G q).injective
  apply LinearMap.ext
  intro z
  rw [baseChange_evaluation]
  let K := integralSingularComplex X
  let h := DualHomology.iota_natural (K.sc q).f.hom (K.sc q).g.hom
    (boundary_comp K q) (fromInteger G g) x
  exact (congrArg (fun f ↦ f (homologyQuotientEquiv K q z)) h).symm

end ANNS.AlgebraicTopology
