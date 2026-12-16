module

public import ANNS.ChapterII.CauchyKernelLimit

/-! # ANNS Exercise II.1(i). Differentiating the Cauchy transform with respect to the parameter -/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology TopologicalSpace ANNS.OneVariable ANNS.OneVariable.Radial

namespace ANNS.ChapterII

open scoped ContDiff Laplacian ComplexConjugate

namespace CauchyOperator

def transform (φ : ℂ → ℂ) : ℂ → ℂ :=
  convolution (fun t : ℂ ↦ t⁻¹) φ (ContinuousLinearMap.mul ℝ ℂ) volume

theorem transform_eq (φ : ℂ → ℂ) (c : ℂ) :
    transform φ c = - ∫ z, (z-c)⁻¹ * φ z := by
  change (∫ t : ℂ, t⁻¹ * φ (c-t)) = _
  rw [← integral_sub_left_eq_self (fun t : ℂ ↦ t⁻¹ * φ (c-t)) volume c, ← integral_neg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    dsimp only
    rw [sub_sub_cancel, ← neg_sub z c, inv_neg, neg_mul]

variable {φ : ℂ → ℂ}

theorem transform_smooth (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    ContDiff ℝ ∞ (transform φ) :=
  hk.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ) kernel_L1 hφ

theorem D_transform (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (c e : ℂ) :
    D e (transform φ) c = transform (D e φ) c := by
  have hi := (hk.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.precompR ℂ (ContinuousLinearMap.mul ℝ ℂ))
    kernel_L1 (hφ.continuous_fderiv (by simp)) c
  rw [D,transform,(hk.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    kernel_L1 (hφ.of_le (by simp)) c).fderiv,convolution_def,ContinuousLinearMap.integral_apply hi]
  rfl

def barred (f : ℂ → ℂ) (c : ℂ) : ℂ := (2 : ℂ)⁻¹ * (D 1 f c + Complex.I * D Complex.I f c)

theorem barred_transform (φ : Test (⊤ : Opens ℂ)) (c : ℂ) :
    barred (transform φ) c = transform (dbar φ) c := by
  have hi (e : ℂ) := kernel_test c (D_smooth φ.contDiff e).continuous
    (φ.hasCompactSupport.fderiv_apply ℝ e)
  have hd (z : ℂ) : (z-c)⁻¹ * dbar φ z = (2 : ℂ)⁻¹ *
      ((z-c)⁻¹ * D 1 φ z + Complex.I * ((z-c)⁻¹ * D Complex.I φ z)) := by
    simp only [dbar,ContinuousLinearMap.comp_apply,testScale_apply,add_apply,smul_apply,
      smul_eq_mul, direction_apply]
    ring
  simp only [barred,D_transform φ.contDiff φ.hasCompactSupport,transform_eq,hd,
    integral_const_mul,integral_add (hi 1) ((hi Complex.I).const_mul Complex.I)]
  ring

end CauchyOperator

end ANNS.ChapterII
