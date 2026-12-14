module

public import ANNS.ChapterI.EuclideanHodgeLaplacian
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # Actual Euclidean integration by parts for complex smooth coefficients

Only the second factor needs compact support. Integrability of all terms is
derived from smoothness and support, and the identity is mathlib's Haar
integration by parts. Complex conjugation is compared with differentiation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory
open scoped ContDiff ComplexConjugate

namespace ANNS.EuclideanHodge
open BoxFormStokes

variable {n : ℕ}

theorem directional_product_integrable {f g : Model n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) (v : Model n) :
    Integrable (fun x ↦ fderiv ℝ f x v*g x) ∧
      Integrable (fun x ↦ f x*fderiv ℝ g x v) ∧ Integrable (fun x ↦ f x*g x) := by
  have hdf : Continuous (fun x ↦ fderiv ℝ f x v) :=
    (hf.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hdg : Continuous (fun x ↦ fderiv ℝ g x v) :=
    (hg.fderiv_right (m := 0) (by simp)).continuous.clm_apply continuous_const
  have hKg : HasCompactSupport (fun x ↦ fderiv ℝ g x v) :=
    (hK.fderiv ℝ).comp_left (g := fun a : Model n →L[ℝ] ℂ ↦ a v) rfl
  exact ⟨(hdf.mul hg.continuous).integrable_of_hasCompactSupport hK.mul_left,
    (hf.continuous.mul hdg).integrable_of_hasCompactSupport hKg.mul_left,
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hK.mul_left⟩

theorem directional_adjoint {f g : Model n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) (v : Model n) :
    (∫ x,fderiv ℝ f x v*g x)= -(∫ x,f x*fderiv ℝ g x v) := by
  obtain ⟨h1,h2,h0⟩ := directional_product_integrable hf hg hK v
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h0
    (fun x _ ↦ hf.differentiable (by simp) x) (fun x _ ↦ hg.differentiable (by simp) x)
  simpa only [neg_neg] using (congrArg Neg.neg h).symm

theorem fderiv_conjugate {g : Model n → ℂ} {x : Model n}
    (hg : DifferentiableAt ℝ g x) (v : Model n) :
    fderiv ℝ (fun y ↦ conj (g y)) x v=conj (fderiv ℝ g x v) := by
  have hd : fderiv ℝ (fun y ↦ conj (g y)) x=Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ g x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x hg.hasFDerivAt).fderiv
  rw [hd]
  rfl

theorem directional_hermitian_adjoint {f g : Model n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hK : HasCompactSupport g) (v : Model n) :
    (∫ x,fderiv ℝ f x v*conj (g x))=∫ x,f x*conj (-fderiv ℝ g x v) := by
  have hg' : ContDiff ℝ ∞ (fun x ↦ conj (g x)) := Complex.conjCLE.contDiff.comp hg
  have hK' : HasCompactSupport (fun x ↦ conj (g x)) := hK.comp_left (map_zero (starRingEnd ℂ))
  rw [directional_adjoint hf hg' hK' v,← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x ↦ by
    change -(f x * fderiv ℝ (fun y ↦ conj (g y)) x v) = f x * conj (-fderiv ℝ g x v)
    rw [fderiv_conjugate (hg.differentiable (by simp) x),map_neg,mul_neg])

end ANNS.EuclideanHodge
