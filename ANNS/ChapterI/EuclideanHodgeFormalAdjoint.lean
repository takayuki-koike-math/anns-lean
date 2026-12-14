module

public import ANNS.ChapterI.EuclideanDirectionalAdjoint
public import ANNS.ChapterI.EuclideanHodgeWedge

/-! # The Euclidean Hodge codifferential is the actual formal adjoint

The determinant/contraction star from Appendix I.8.59 satisfies both the
Hermitian wedge characterization and integration by parts. No formal-adjoint
identity is supplied as an assumption. Only the one-form needs compact support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory ContinuousAlternatingMap
open scoped ContDiff ComplexConjugate

namespace ANNS.EuclideanHodge
open BoxFormStokes

variable {n : ℕ}

theorem oneCoefficient_fderiv {η : Model n → Model n [⋀^Fin 1]→L[ℝ] ℂ}
    {x : Model n} (hη : DifferentiableAt ℝ η x) (i : Fin (n+1)) (v : Model n) :
    fderiv ℝ (fun y ↦ oneCoefficient n i (η y)) x v=
      oneCoefficient n i (fderiv ℝ η x v) := by
  have h := (((oneCoefficient n i).restrictScalars ℝ).hasFDerivAt.comp x hη.hasFDerivAt).fderiv
  exact congrArg (fun L : Model n →L[ℝ] ℂ ↦ L v) h

theorem codifferential_formal_adjoint {f : Model n → ℂ}
    {η : Model n → Model n [⋀^Fin 1]→L[ℝ] ℂ}
    (hf : ContDiff ℝ ∞ f) (hη : ContDiff ℝ ∞ η) (hK : HasCompactSupport η)
    (v₀ : Fin 0 → Model n) :
    (∫ x,∑ i,fderiv ℝ f x (frame n i)*conj (oneCoefficient n i (η x)))=
      ∫ x,f x*conj (codifferentialOne n η x v₀) := by
  have hg (i : Fin (n+1)) : ContDiff ℝ ∞ (fun x ↦ oneCoefficient n i (η x)) :=
    ((oneCoefficient n i).restrictScalars ℝ).contDiff.comp hη
  have hKg (i : Fin (n+1)) : HasCompactSupport (fun x ↦ oneCoefficient n i (η x)) :=
    hK.comp_left (g := fun a ↦ oneCoefficient n i a) (map_zero _)
  have hi₁ (i : Fin (n+1)) :
      Integrable (fun x ↦ fderiv ℝ f x (frame n i)*conj (oneCoefficient n i (η x))) :=
    (directional_product_integrable hf (Complex.conjCLE.contDiff.comp (hg i))
      ((hKg i).comp_left (g := fun z : ℂ ↦ conj z) (map_zero _)) (frame n i)).1
  have hi₂ (i : Fin (n+1)) :
      Integrable (fun x ↦ f x*conj (-oneCoefficient n i (fderiv ℝ η x (frame n i)))) := by
    have hc : Continuous (fun x ↦ oneCoefficient n i (fderiv ℝ η x (frame n i))) :=
      (oneCoefficient n i).continuous.comp
        ((hη.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const)
    have hk : HasCompactSupport (fun x ↦ oneCoefficient n i (fderiv ℝ η x (frame n i))) :=
      (hK.fderiv ℝ).comp_left
        (g := fun a : Model n →L[ℝ] (Model n [⋀^Fin 1]→L[ℝ] ℂ) ↦ oneCoefficient n i (a (frame n i)))
        (by simp)
    exact (hf.continuous.mul (Complex.conjCLE.continuous.comp hc.neg)).integrable_of_hasCompactSupport
      ((hk.neg.comp_left (g := fun z : ℂ ↦ conj z) (map_zero _)).mul_left)
  calc
    _ = ∑ i,∫ x,fderiv ℝ f x (frame n i)*conj (oneCoefficient n i (η x)) :=
      integral_finsetSum _ (fun i _ ↦ hi₁ i)
    _ = ∑ i,∫ x,f x*conj (-oneCoefficient n i (fderiv ℝ η x (frame n i))) := by
      apply Finset.sum_congr rfl
      intro i _
      have h := directional_hermitian_adjoint hf (hg i) (hKg i) (frame n i)
      simpa only [oneCoefficient_fderiv (hη.differentiable (by simp) _)] using h
    _ = ∫ x,∑ i,f x*conj (-oneCoefficient n i (fderiv ℝ η x (frame n i))) :=
      (integral_finsetSum _ (fun i _ ↦ hi₂ i)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x ↦ by
        change (∑ i,f x*conj (-oneCoefficient n i (fderiv ℝ η x (frame n i))))=
          f x*conj (codifferentialOne n η x v₀)
        rw [codifferentialOne_coefficient n (hη.differentiable (by simp) x)]
        simp [map_neg,_root_.map_sum,Finset.mul_sum])

end ANNS.EuclideanHodge
