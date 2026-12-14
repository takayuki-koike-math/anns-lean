module

public import ANNS.ChapterI.UCTPureTensor

/-! # ANNS (23) is natural in spaces and coefficients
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
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (G : Type*) [AddCommGroup G]
    [DivisibleBy G ℤ] [Module.IsTorsionFree ℤ G]

open Integral.SimplicialCochains

def singularPullback (F : Type*) [AddCommGroup F] (f : C(Y,X)) (q : ℕ) :
    SingularCohomology X F q →ₗ[ℤ] SingularCohomology Y F q :=
  (ordinaryCohomologyEquiv (simplices Y) F q).toLinearMap.comp
    ((cohomologyPullback F (TopCat.toSSet.map (TopCat.ofHom f)) q).comp
      (ordinaryCohomologyEquiv (simplices X) F q).symm.toLinearMap)

theorem singularPullback_coeff {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : C(Y,X)) (p : A →ₗ[ℤ] B) (q : ℕ) (x : SingularCohomology X A q) :
    singularPullback B f q (ordinaryCoefficientMap (simplices X) p q x) =
      ordinaryCoefficientMap (simplices Y) p q (singularPullback A f q x) := by
  simp only [singularPullback,LinearMap.comp_apply,LinearEquiv.coe_coe]
  rw [ordinaryCohomologyEquiv_symm_coefficient,← ordinaryCohomologyEquiv_coefficient]
  exact congrArg (ordinaryCohomologyEquiv (simplices Y) B q)
    (coefficientCohomology_pullback (simplices X) p (TopCat.toSSet.map (TopCat.ofHom f)) q
      ((ordinaryCohomologyEquiv (simplices X) A q).symm x)).symm

theorem baseChange_natural (f : C(Y,X)) (q : ℕ)
    [Module.Finite ℤ (IntegralSingularHomology X q)] [Module.Finite ℤ (IntegralSingularHomology Y q)]
    (hx : ∀ i, i+1 = q → Module.Finite ℤ (IntegralSingularHomology X i))
    (hy : ∀ i, i+1 = q → Module.Finite ℤ (IntegralSingularHomology Y i))
    (t : SingularCohomology X ℤ q ⊗[ℤ] G) :
    singularPullback G f q (baseChange X G q hx t) =
      baseChange Y G q hy ((singularPullback ℤ f q).rTensor G t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x g =>
    rw [LinearMap.rTensor_tmul,baseChange_tmul,baseChange_tmul,singularPullback_coeff]
  | add x y hx hy => simp only [map_add,hx,hy]

theorem baseChange_coefficient {F : Type*} [AddCommGroup F] [DivisibleBy F ℤ]
    [Module.IsTorsionFree ℤ F] (p : G →ₗ[ℤ] F) (q : ℕ)
    [Module.Finite ℤ (IntegralSingularHomology X q)]
    (hx : ∀ i, i+1 = q → Module.Finite ℤ (IntegralSingularHomology X i))
    (t : SingularCohomology X ℤ q ⊗[ℤ] G) :
    ordinaryCoefficientMap (simplices X) p q (baseChange X G q hx t) =
      baseChange X F q hx (p.lTensor _ t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x g =>
    rw [LinearMap.lTensor_tmul,baseChange_tmul,baseChange_tmul]
    refine Quotient.inductionOn x ?_
    intro a
    apply congrArg Submodule.Quotient.mk
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    exact map_zsmul p (a.val z) g
  | add x y ha hb => simp only [map_add,ha,hb]

end ANNS.AlgebraicTopology
