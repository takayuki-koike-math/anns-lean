module

public import ANNS.ChapterI.LocalConvolutionTests

/-! # I.8.38(ii): local weak d-bar commutes with actual smooth convolution

Only local integrability is required. The weak derivative is tested against
the actual translated compact kernel, and differentiation of convolution is
proved using mathlib's compact-support differentiation theorem.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function MeasureTheory
open scoped SchwartzMap ContDiff Convolution

namespace ANNS.LocalConvolution
open WeakWirtinger

def convolution {n : ℕ} (θ f : Space n → ℂ) : Space n → ℂ :=
  f ⋆[ContinuousLinearMap.mul ℝ ℂ,volume] θ

theorem convolution_apply {n : ℕ} (θ f : Space n → ℂ) (x : Space n) :
    convolution θ f x=∫ y,f y*θ (x-y) := rfl

theorem derivative_formula {n : ℕ} {θ f : Space n → ℂ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (hf : LocallyIntegrable f)
    (x v : Space n) :
    fderiv ℝ (convolution θ f) x v=∫ y,f y*fderiv ℝ θ (x-y) v := by
  unfold convolution
  rw [(hs.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
    hf (hc.of_le (by simp)) x).fderiv]
  rw [convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℂ) hf (hs.fderiv ℝ)
    (hc.continuous_fderiv (by simp)) x v]
  rfl

theorem derivative_integrable {n : ℕ} {θ f : Space n → ℂ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (hf : LocallyIntegrable f)
    (x v : Space n) : Integrable (fun y ↦ f y*fderiv ℝ θ (x-y) v) :=
  (hs.fderiv_apply ℝ v).convolutionExists_right (ContinuousLinearMap.mul ℝ ℂ) hf
    ((hc.continuous_fderiv (by simp)).clm_apply continuous_const) x

theorem dbar_formula {n : ℕ} {θ f : Space n → ℂ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (hf : LocallyIntegrable f)
    (j : Fin n) (x : Space n) :
    dbar j (convolution θ f) x=∫ y,dbar j θ (x-y)*f y := by
  rw [dbar,derivative_formula hc hs hf,derivative_formula hc hs hf]
  calc
    _ = ∫ y,(1/2 : ℂ)*(f y*fderiv ℝ θ (x-y) (realDirection j)+
        Complex.I*(f y*fderiv ℝ θ (x-y) (imagDirection j))) := by
      rw [integral_const_mul,integral_add (derivative_integrable hc hs hf x _)
        ((derivative_integrable hc hs hf x _).const_mul Complex.I),integral_const_mul]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with y
      simp only [dbar]
      ring

theorem dbar_convolution {n : ℕ} {θ f g : Space n → ℂ}
    (hc : ContDiff ℝ ∞ θ) (hs : HasCompactSupport θ) (hf : LocallyIntegrable f)
    (j : Fin n) (hw : LocalWeakWirtinger.HasDbarOn univ f g j) :
    dbar j (convolution θ f)=convolution θ g := by
  funext x
  rw [dbar_formula hc hs hf,← weak_test hc hs j hw,convolution_apply]
  apply integral_congr_ae
  filter_upwards [] with y
  exact mul_comm _ _

end ANNS.LocalConvolution
