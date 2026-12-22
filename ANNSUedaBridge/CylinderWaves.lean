module

public import ANNSUedaBridge.CylinderWirtinger

/-! # ANNS III.3.12. The periodic characters in the horizontal variable. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory


open Complex

def freq (A : ℝ) (n : ℤ) := 2 * Real.pi * n / A

def wave (k x : ℝ) : ℂ := exp (I * (k:ℂ) * x)

theorem wave_norm (k x : ℝ) : ‖wave k x‖ = 1 := by
  rw [wave,norm_exp]
  simp

theorem wave_add (k x y : ℝ) : wave k (x+y) = wave k x * wave k y := by
  simp only [wave,ofReal_add,mul_add,exp_add]

theorem wave_mul (k t x : ℝ) : wave (k+t) x = wave k x * wave t x := by
  simp only [wave,ofReal_add,mul_add,add_mul,exp_add]

theorem wave_deriv (k x : ℝ) : HasDerivAt (wave k) (wave k x * (I * k)) x := by
  simpa only [Complex.ofReal_one,mul_one] using!
    (((hasDerivAt_id' x).ofReal_comp.const_mul (I * k)).cexp)

theorem wave_period (hA : 0 < A) (n : ℤ) : Periodic (wave (freq A n)) A := by
  intro x
  rw [wave_add]
  have h : wave (freq A n) A = 1 := by
    unfold wave freq
    push_cast
    rw [show I * (2 * (Real.pi:ℂ) * n / (A:ℂ)) * A = n * (2 * Real.pi * I) by
      have h' := Complex.ofReal_ne_zero.mpr hA.ne'
      field_simp]
    exact exp_int_mul_two_pi_mul_I n
  rw [h,mul_one]

theorem freq_add (A : ℝ) (i j : ℤ) : freq A (i+j) = freq A i + freq A j := by
  simp [freq,mul_add,add_div]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
