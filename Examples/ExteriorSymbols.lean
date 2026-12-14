import ANNS.ChapterI.ExteriorTestCodifferential
import ANNS.ChapterI.EuclideanCodifferentialSymbol

open ANNS.ExteriorSymbol
open scoped ContDiff
noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

example (ξ : E →L[ℝ] ℝ) (p : ℕ) :
    laplaceSymbol (F := ℂ) ξ (sharp ξ) p=
      -(‖ξ‖^2) • ContinuousLinearMap.id ℂ (E [⋀^Fin p]→L[ℝ] ℂ) := covector_laplaceSymbol ξ p

example {ξ : E →L[ℝ] ℝ} (hξ : ξ ≠ 0) (p : ℕ) :
    Function.Bijective (laplaceSymbol (F := ℂ) ξ (sharp ξ) p) := covector_laplaceSymbol_bijective hξ p

example (v : Fin n → E) (p : ℕ) {a : E → E [⋀^Fin p]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a) (x : E) :
    coordinateLaplace v p a x= -∑ i,fderiv ℝ (fun y ↦ fderiv ℝ a y (v i)) x (v i) :=
  coordinateLaplace_eq_second_derivatives v p ha x

example (U : TopologicalSpace.Opens E) (v : Fin n → E) (p : ℕ) :
    Continuous (testLaplace (F := ℂ) U v p) := (testLaplace U v p).continuous

example (U : TopologicalSpace.Opens E) (p : ℕ) :
    testLaplace (F := ℂ) U (fun i : Fin 0 ↦ i.elim0) p=0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply TestFunction.ext
  intro x
  rw [testLaplace_eq_second_derivatives]
  simp
