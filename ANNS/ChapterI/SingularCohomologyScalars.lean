module

public import ANNS.ChapterI.SingularCohomologyLocal
public import ANNS.ChapterI.DualHomologyScalars

/-! # Complex-linear evaluation for ordinary singular cohomology

The underlying singular chains and quotient are unchanged. Complex
scalars act by postcomposition on actual complex-valued cochains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory

namespace ANNS.AlgebraicTopology

universe u
variable (X : Type u) [TopologicalSpace X]
    (F : Type*) [AddCommGroup F] [Module ℂ F]

instance singularComplexModule (q : ℕ) : Module ℂ (SingularCohomology X F q) :=
  DualHomology.coefficientModule (S := ℂ) (M := F)
    ((integralSingularComplex X).sc q).f.hom ((integralSingularComplex X).sc q).g.hom
      (ChainCohomology.boundary_comp (integralSingularComplex X) q)

theorem singularEvaluation_smul (q : ℕ) (z : ℂ) (x : SingularCohomology X F q) :
    ChainCohomology.evaluation (integralSingularComplex X) F q (z • x)=
      z • ChainCohomology.evaluation (integralSingularComplex X) F q x := by
  unfold ChainCohomology.evaluation
  rw [LinearMap.comp_apply,DualHomology.iota_coefficient_smul]
  rfl

def singularEvaluationComplex (q : ℕ) :
    SingularCohomology X F q →ₗ[ℂ] (IntegralSingularHomology X q →ₗ[ℤ] F) where
  toFun := ChainCohomology.evaluation (integralSingularComplex X) F q
  map_add' := (ChainCohomology.evaluation (integralSingularComplex X) F q).map_add
  map_smul' := singularEvaluation_smul X F q

local instance complexModuleDivisible : DivisibleBy F ℤ where
  div x k := (k : ℂ)⁻¹ • x
  div_zero x := by simp
  div_cancel {k} x hk := by
    rw [← Int.cast_smul_eq_zsmul ℂ,smul_smul, mul_inv_cancel₀ (Int.cast_ne_zero.mpr hk),one_smul]

def singularCohomologyComplexEquiv (q : ℕ) :
    SingularCohomology X F q ≃ₗ[ℂ] (IntegralSingularHomology X q →ₗ[ℤ] F) :=
  LinearEquiv.ofBijective (singularEvaluationComplex X F q)
    (singularCohomologyDivisibleEquiv X F q).bijective

def singularCohomologyZeroComplexEquiv [PathConnectedSpace X] :
    SingularCohomology X F 0 ≃ₗ[ℂ] F :=
  { singularCohomologyZeroEquiv X F with
    map_smul' := by
      intro z x
      change (singularCohomologyComplexEquiv X F 0 (z • x)) _=
        z • (singularCohomologyComplexEquiv X F 0 x) _
      rw [map_smul]
      rfl }

theorem singularCohomologyZeroComplexEquiv_apply [PathConnectedSpace X]
    (x : SingularCohomology X F 0) :
    singularCohomologyZeroComplexEquiv X F x=singularCohomologyZeroEquiv X F x := rfl

end ANNS.AlgebraicTopology
