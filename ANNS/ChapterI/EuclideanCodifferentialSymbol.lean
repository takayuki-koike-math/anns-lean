module

public import ANNS.ChapterI.ExteriorCoordinateOperators

/-! # The metric principal symbol of the coordinate codifferential

In an actual orthonormal basis, the multiplier commutator is contraction by
minus the Riesz vector of df. Together with the proved exterior-derivative
commutator this yields the metric scalar anticommutator, in every degree.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ContinuousAlternatingMap
open scoped Classical

namespace ANNS.ExteriorSymbol

variable {E F ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem sharp_eq_orthonormal_sum (b : OrthonormalBasis ι ℝ E) (ξ : E →L[ℝ] ℝ) :
    sharp ξ=∑ i,ξ (b i) • b i := by
  calc
    sharp ξ=∑ i,inner ℝ (b i) (sharp ξ) • b i := (b.sum_repr' (sharp ξ)).symm
    _=∑ i,ξ (b i) • b i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm]
      exact congrArg (fun r : ℝ ↦ r • b i) InnerProductSpace.toDual_symm_apply

theorem metric_codifferential_commutator (b : OrthonormalBasis ι ℝ E) (p : ℕ)
    {f : E → ℝ} {a : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E}
    (hf : DifferentiableAt ℝ f x) (ha : DifferentiableAt ℝ a x) :
    coordinateCodifferential b p (fun y ↦ f y • a y) x-
      f x • coordinateCodifferential b p a x=
      -contractionCLM (sharp (fderiv ℝ f x)) p (a x) := by
  rw [coordinateCodifferential_commutator b p hf ha,sharp_eq_orthonormal_sum b]

theorem metric_codifferential_linear_multiplier (b : OrthonormalBasis ι ℝ E)
    (ξ : E →L[ℝ] ℝ) (p : ℕ)
    {a : E → E [⋀^Fin (p+1)]→L[ℝ] F} {x : E} (ha : DifferentiableAt ℝ a x) :
    coordinateCodifferential b p (fun y ↦ ξ y • a y) x-
      ξ x • coordinateCodifferential b p a x= -contractionCLM (sharp ξ) p (a x) := by
  simpa only [ContinuousLinearMap.fderiv] using metric_codifferential_commutator b p ξ.differentiableAt ha

end ANNS.ExteriorSymbol
