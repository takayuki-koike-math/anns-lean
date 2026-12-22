module

public import ANNSUedaBridge.CylinderWaves

/-! # ANNS III.3.12. A right inverse of ∂̄ on each horizontal mode. -/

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

def mode (k : ℝ) (f : ℝ → ℂ) (z : ℂ) := wave k z.re * f z.im

theorem mode_norm (k : ℝ) (f : ℝ → ℂ) (z : ℂ) : ‖mode k f z‖ = ‖f z.im‖ := by
  rw [mode,norm_mul,wave_norm,one_mul]

theorem mode_period (hA : 0 < A) (n : ℤ) (f : ℝ → ℂ) : Periodic (mode (freq A n) f) A := by
  intro z
  simp only [mode,add_re,add_im,ofReal_re,ofReal_im,add_zero,wave_period hA n z.re]

theorem mode_mul (f g : ℝ → ℂ) (z : ℂ) :
    mode (freq A (i+j)) (f*g) z = mode (freq A i) f z * mode (freq A j) g z := by
  rw [mode,mode,mode,freq_add,wave_mul,Pi.mul_apply]
  ring

def correction (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ := -2*I * solve k f y
def partner (k : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ := 2*k*solve k f y - f y

theorem correction_cont (d : Decays f M) (k : ℝ) : Continuous (correction k f) :=
  continuous_const.mul (solve_continuous d _)
theorem partner_cont (d : Decays f M) (k : ℝ) : Continuous (partner k f) :=
  (continuous_const.mul (solve_continuous d _)).sub d.cont

theorem correction_bound (d : Decays f M) (k y : ℝ) : ‖correction k f y‖ ≤ 4*M := by
  rw [correction,norm_mul,norm_mul,norm_I,norm_neg,Complex.norm_ofNat]
  linarith only [solve_norm d k y]

theorem partner_bound (d : Decays f M) (k y : ℝ) : ‖partner k f y‖ ≤ 3*M := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs]
  linarith only [solve_mul d k y,d.sup y]

theorem correction_deriv (d : Decays f M) (k : ℝ) (z : ℂ) :
    HasFDerivAt (mode k (correction k f)) (jac (mode k (partner k f) z) (mode k f z)) z := by
  refine jac_prod (wave_deriv k _) ((solve_deriv d k _).const_mul (-2*I)) _ _ ?_ ?_
  · simp only [mode,partner]
    ring_nf
    simp only [I_sq]
    ring
  · simp only [mode,partner]
    ring

end Renormalization
end
end ANNS.ChapterIII.Dynamics
