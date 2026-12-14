module

public import ANNS.ChapterI.AngularForm
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Mini-Exercise I.8.48(ii): the period is 2 pi and the form is not exact

The curve is the actual exponential parametrization. Non-exactness follows
from the fundamental theorem of calculus applied to any proposed primitive,
as in Appendix pp.851–852. The cohomology-basis claim in part (iii) is separate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory

namespace ANNS.AngularForm

def circle (t : ℝ) : ℂ := Complex.exp ((2*Real.pi*Complex.I)*(t : ℂ))

theorem circle_ne_zero (t : ℝ) : circle t ≠ 0 := Complex.exp_ne_zero _

theorem circle_zero : circle 0=1 := by simp [circle]

theorem circle_one : circle 1=1 := by simp [circle,Complex.exp_two_pi_mul_I]

theorem circle_hasDerivAt (t : ℝ) :
    HasDerivAt circle (circle t*(2*Real.pi*Complex.I)) t := by
  have h₀ : HasDerivAt (fun t : ℝ ↦ (2*Real.pi*Complex.I)*(t : ℂ))
      (2*Real.pi*Complex.I) t := by
    simpa only [Complex.ofRealCLM_apply,Complex.ofReal_one,mul_one] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2*Real.pi*Complex.I)
  have h := (Complex.hasStrictFDerivAt_exp_real ((2*Real.pi*Complex.I)*(t : ℂ))).hasFDerivAt.comp_hasDerivAt t h₀
  convert! h using 1

theorem circle_tangent (t : ℝ) :
    omega (circle t) (fun _ ↦ circle t*(2*Real.pi*Complex.I))=(2*Real.pi : ℂ) := by
  rw [omega_apply,← mul_assoc,inv_mul_cancel₀ (circle_ne_zero t),one_mul]
  simp

theorem circle_pullback (t : ℝ) :
    omega (circle t) (fun _ ↦ deriv circle t)=(2*Real.pi : ℂ) := by
  rw [(circle_hasDerivAt t).deriv,circle_tangent]

theorem circle_integral :
    (∫ t in (0 : ℝ)..1,omega (circle t) (fun _ ↦ deriv circle t))=(2*Real.pi : ℂ) := by
  simp only [circle_pullback,intervalIntegral.integral_const,sub_zero,one_smul]

/-- No differentiable complex-valued primitive exists on the punctured plane. -/
theorem not_exact : ¬ ∃ f : ℂ → ℂ,
    (∀ z : ℂ,z ≠ 0 → DifferentiableAt ℝ f z) ∧
    (∀ z : ℂ,z ≠ 0 → ∀ u : ℂ,fderiv ℝ f z u=omega z (fun _ ↦ u)) := by
  rintro ⟨f,hf,hd⟩
  have hcomp (t : ℝ) : HasDerivAt (fun t ↦ f (circle t)) (2*Real.pi : ℂ) t := by
    have h := (hf (circle t) (circle_ne_zero t)).hasFDerivAt.comp_hasDerivAt t
      (circle_hasDerivAt t)
    rw [hd (circle t) (circle_ne_zero t),circle_tangent] at h
    exact h
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0 : ℝ)) (b := 1) (fun t _ ↦ hcomp t) intervalIntegrable_const
  have hz : (2*Real.pi : ℂ)=0 := by
    simpa only [intervalIntegral.integral_const,sub_zero,one_smul,circle_one,circle_zero,sub_self]
      using H
  exact (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) hz

end ANNS.AngularForm
