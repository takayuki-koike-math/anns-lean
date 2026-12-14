module

public import ANNS.ChapterI.ExteriorCoefficientAdjoint
public import ANNS.ChapterI.ExteriorCoordinateLaplacian

/-! # All-degree Euclidean form Laplacian energy

For the constant metric specified by a finite basis, the actual form
Laplacian has the gradient energy identity and a nonnegative quadratic form.
The second form alone needs compact support in the polarized identity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Function Module MeasureTheory
open scoped ContDiff Classical

namespace ANNS.ExteriorSymbol

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Fintype ι] (b : Basis ι ℝ E) (p : ℕ)
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem coefficientPair_second_derivative
    {a c : E → E [⋀^Fin p]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hK : HasCompactSupport c) (v : E) :
    (∫ x,coefficientPair b p (-fderiv ℝ (fun y ↦ fderiv ℝ a y v) x v) (c x) ∂μ)=
      ∫ x,coefficientPair b p (fderiv ℝ a x v) (fderiv ℝ c x v) ∂μ := by
  have h := coefficientPair_directional_adjoint b p μ (directional_contDiff ha v) hc hK v
  simpa only [← coefficientPairBilinear_apply,map_neg,_root_.neg_apply,
    integral_neg,neg_neg] using congrArg Neg.neg h

theorem coordinateLaplace_gradient_identity
    {a c : E → E [⋀^Fin p]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a) (hc : ContDiff ℝ ∞ c) (hK : HasCompactSupport c) :
    (∫ x,coefficientPair b p (coordinateLaplace b p a x) (c x) ∂μ)=
      ∑ i,∫ x,coefficientPair b p (fderiv ℝ a x (b i)) (fderiv ℝ c x (b i)) ∂μ := by
  have hpoint (x : E) : coefficientPair b p (coordinateLaplace b p a x) (c x)=
      ∑ i,coefficientPair b p (-fderiv ℝ (fun y ↦ fderiv ℝ a y (b i)) x (b i)) (c x) := by
    rw [coordinateLaplace_eq_second_derivatives b p ha]
    change coefficientPairBilinear b p (-∑ i,_) (c x)=
      ∑ i,coefficientPairBilinear b p (-_) (c x)
    simp only [map_neg,map_sum,_root_.neg_apply,_root_.sum_apply,
      Finset.sum_neg_distrib]
  have hi (i : ι) : Integrable
      (fun x ↦ coefficientPair b p (-fderiv ℝ (fun y ↦ fderiv ℝ a y (b i)) x (b i)) (c x)) μ :=
    CompactBilinearAdjoint.integrable μ (coefficientPairBilinear b p)
      (directional_contDiff (directional_contDiff ha (b i)) (b i)).continuous.neg hc.continuous hK
  simp_rw [hpoint]
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hi i)]
  exact Finset.sum_congr rfl (fun i _ ↦ coefficientPair_second_derivative b p μ ha hc hK (b i))

theorem coordinateLaplace_energy_nonneg
    {a : E → E [⋀^Fin p]→L[ℝ] ℂ}
    (ha : ContDiff ℝ ∞ a) (hK : HasCompactSupport a) :
    0 ≤ (∫ x,coefficientPair b p (coordinateLaplace b p a x) (a x) ∂μ).re := by
  rw [coordinateLaplace_gradient_identity b p μ ha ha hK,Complex.re_sum]
  apply Finset.sum_nonneg
  intro i _
  have hD : Continuous (fun x ↦ fderiv ℝ a x (b i)) :=
    (directional_contDiff ha (b i)).continuous
  have hKD : HasCompactSupport (fun x ↦ fderiv ℝ a x (b i)) :=
    (hK.fderiv ℝ).comp_left (g := fun L : E →L[ℝ] E [⋀^Fin p]→L[ℝ] ℂ ↦ L (b i)) rfl
  have hi : Integrable (fun x ↦ coefficientPair b p (fderiv ℝ a x (b i)) (fderiv ℝ a x (b i))) μ :=
    CompactBilinearAdjoint.integrable μ (coefficientPairBilinear b p) hD hD hKD
  rw [← RCLike.re_eq_complex_re,← integral_re hi]
  exact integral_nonneg (fun x ↦ coefficientPair_self_nonneg b p _)

end ANNS.ExteriorSymbol
