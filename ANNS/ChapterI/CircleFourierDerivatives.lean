module

public import ANNS.ChapterI.CircleFourierCriterion
public import ANNS.ChapterI.CircleDifferentialOperators

/-! # Fourier coefficients of the actual derivatives of smooth periodic functions

Integration by parts on one period gives multiplication by `i*n` at every
derivative order, including frequency zero. These are actual derivatives
of functions on R, not derivative identities postulated for coefficients.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Classical

namespace ANNS.CircleSobolev

theorem circle_period_pos : 0 < 2*Real.pi := by positivity

def periodicCoefficient (f : ℝ → ℂ) (n : ℤ) : ℂ := fourierCoeffOn circle_period_pos f n

theorem periodicCoefficient_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) (n : ℤ) :
    periodicCoefficient (deriv f) n=((n : ℂ)*Complex.I)*periodicCoefficient f n := by
  have hd : ∀ x,HasDerivAt f (deriv f x) x := fun x ↦ (hf.differentiable (by simp) x).hasDerivAt
  have hc : Continuous (deriv f) := by
    simpa only [iteratedDeriv_one] using (ANNS.CircleOperators.iteratedDeriv_smooth hf 1).continuous
  have hint : IntervalIntegrable (deriv f) volume 0 (2*Real.pi) := hc.intervalIntegrable _ _
  have hend : f (2*Real.pi)-f 0=0 := by
    have h := hp 0
    simpa only [zero_add,sub_eq_zero] using h
  by_cases hn : n=0
  · subst n
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x) hint
    rw [hend] at h
    simp only [periodicCoefficient,fourierCoeffOn_eq_integral,Int.cast_zero,zero_mul,
      Int.neg_zero,fourier_zero,one_smul,sub_zero]
    simp only [h,smul_zero]
  · have h := fourierCoeffOn_of_hasDerivAt circle_period_pos hn (fun x _ ↦ hd x) hint
    simp only [hend,mul_zero,zero_sub,Complex.ofReal_mul,Complex.ofReal_ofNat] at h
    simp only [Complex.ofReal_zero,sub_zero,neg_mul] at h
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have halg (b : ℂ) : 1 / (-(2*(Real.pi : ℂ)*Complex.I*n)) * (-(2*(Real.pi : ℂ)*b))=
        b/((n : ℂ)*Complex.I) := by
      field_simp [hnC,hpi,Complex.I_ne_zero]
    rw [halg] at h
    have H := (eq_div_iff (mul_ne_zero hnC Complex.I_ne_zero)).mp h
    simpa only [periodicCoefficient,mul_comm] using H.symm

theorem periodicCoefficient_iteratedDeriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hp : Periodic f (2*Real.pi)) (m : ℕ) (n : ℤ) :
    periodicCoefficient (iteratedDeriv m f) n=((n : ℂ)*Complex.I)^m*periodicCoefficient f n := by
  induction m with
  | zero => simp [iteratedDeriv_zero]
  | succ m ih =>
      rw [iteratedDeriv_succ,periodicCoefficient_deriv (ANNS.CircleOperators.iteratedDeriv_smooth hf m)
        (ANNS.CircleOperators.periodic_iteratedDeriv hp m),ih,pow_succ]
      ring

end ANNS.CircleSobolev
