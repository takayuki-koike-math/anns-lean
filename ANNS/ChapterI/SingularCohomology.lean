module

public import ANNS.ChapterI.SingularHomology
public import ANNS.ChapterI.ChainCohomology
public import ANNS.ChapterI.TorsionFreeHom
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Actual singular cochains and divisible coefficients near ANNS I.7.22

Cohomology is the kernel/image quotient of the dual of the actual singular
chain complex. Its evaluation isomorphism is tied to mathlib's categorical
singular homology via the proved concrete kernel/image description.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
open scoped TensorProduct

namespace ANNS.AlgebraicTopology

universe u
variable (X : Type u) [TopologicalSpace X]

abbrev integralSingularComplex : ChainComplex (ModuleCat.{u} ℤ) ℕ :=
  (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ (ULift.{u} ℤ))

/-- Singular cohomology with arbitrary abelian coefficients, as an actual quotient. -/
abbrev SingularCohomology (M : Type*) [AddCommGroup M] (q : ℕ) :=
  ChainCohomology.cohomology (integralSingularComplex X) M q

/-- Equation (21), with no universal coefficient theorem assumed. -/
def singularCohomologyDivisibleEquiv (M : Type*) [AddCommGroup M] [DivisibleBy M ℤ]
    (q : ℕ) : SingularCohomology X M q ≃ₗ[ℤ] (IntegralSingularHomology X q →ₗ[ℤ] M) :=
  (ChainCohomology.equivalenceOfBaer (integralSingularComplex X) M
    (Module.Baer.of_divisible M) q).toAddEquiv.toIntLinearEquiv

/-- The isomorphism is exactly evaluation of cocycles on homology classes. -/
theorem singularCohomologyDivisibleEquiv_apply
    (M : Type*) [AddCommGroup M] [DivisibleBy M ℤ] (q : ℕ)
    (z : SingularCohomology X M q) :
    singularCohomologyDivisibleEquiv X M q z =
      ChainCohomology.evaluation (integralSingularComplex X) M q z := rfl

/-- I.7.22(i), applied to the actual integral singular homology group. -/
def mini_exercise_7_22_i (M : Type*) [AddCommGroup M] [Module.IsTorsionFree ℤ M]
    (q : ℕ) [Module.Finite ℤ (IntegralSingularHomology X q)] :
    Module.Dual ℤ (IntegralSingularHomology X q) ⊗[ℤ] M ≃ₗ[ℤ]
      (IntegralSingularHomology X q →ₗ[ℤ] M) :=
  TorsionFreeHom.dualTensorHomEquiv

/-- The isomorphism (391) in the Appendix, before the integral-cohomology tensor step. -/
def singularCohomologyDualTensorEquiv (M : Type*) [AddCommGroup M]
    [DivisibleBy M ℤ] [Module.IsTorsionFree ℤ M]
    (q : ℕ) [Module.Finite ℤ (IntegralSingularHomology X q)] :
    SingularCohomology X M q ≃ₗ[ℤ]
      Module.Dual ℤ (IntegralSingularHomology X q) ⊗[ℤ] M :=
  (singularCohomologyDivisibleEquiv X M q).trans (mini_exercise_7_22_i X M q).symm

end ANNS.AlgebraicTopology
