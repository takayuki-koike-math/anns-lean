module

import ANNS.ChapterI.UCTPureTensor

/-! ANNS (20), (23) and I.7.23 with the stated finiteness hypotheses. -/

noncomputable section
open ANNS

open AlgebraicTopology CategoryTheory.Abelian Function
open scoped TensorProduct

variable (X : Type) [TopologicalSpace X]

example (G : Type) [AddCommGroup G] (q : ℕ) :
    Injective (extInclusion X G q) ∧
    (extInclusion X G q).range = (evalSingular X G (q+1)).ker ∧
    Surjective (evalSingular X G (q+1)) :=
  universal_coefficients X G q

example [Module.Finite ℤ (IntegralSingularHomology X 1)] :
    Nonempty (Submodule.torsion ℤ (SingularCohomology X ℤ 2) ≃ₗ[ℤ]
      Submodule.torsion ℤ (IntegralSingularHomology X 1)) :=
  mini_exercise_7_23 X

variable [∀ i, Module.Finite ℤ (IntegralSingularHomology X i)] (q : ℕ)

example : SingularCohomology X ℤ q ⊗[ℤ] ℝ ≃ₗ[ℤ] SingularCohomology X ℝ q :=
  mini_exercise_7_22_ii X ℝ q

example : SingularCohomology X ℤ q ⊗[ℤ] ℂ ≃ₗ[ℤ] SingularCohomology X ℂ q :=
  mini_exercise_7_22_ii X ℂ q
