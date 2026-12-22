module

public import ANNSUedaBridge.CylinderSample
public import Mathlib.Analysis.Fourier.AddCircle

/-! # ANNS III.3.12. Fourier reconstruction in a window. -/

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


theorem freq_wave (A : ℝ) (n : ℤ) (x : ℝ) :
    fourier n (x : AddCircle A) = wave (freq A n) x := by
  rw [fourier_coe_apply,wave,freq]
  push_cast
  congr 1
  ring

theorem Window.ends (d : Window f M) (hA : 1 ≤ A) : f (-1/2) = f (-1/2 + A) := by
  rw [d.off _ (by norm_num),d.off _ ((show 1/2 ≤ -1/2 + A by linarith).trans (le_abs_self _))]

theorem Window.coefficient [Fact (0 < A)] (d : Window f M) (hA : 1 ≤ A) (n : ℤ) :
    fourierCoeff (AddCircle.liftIoc A (-1/2) f) n = sample A f n := by
  rw [fourierCoeff_liftIoc_eq,fourierCoeffOn_eq_integral,sample,window,add_sub_cancel_left]
  have h : Continuous (fun x => wave (-freq A n) x * f x) :=
    (continuous_iff_continuousAt.mpr fun x => (wave_deriv _ x).continuousAt).mul d.cont
  have hw (x : ℝ) : fourier (-n) (x : AddCircle A) • f x = wave (-freq A n) x * f x := by
    rw [freq_wave,smul_eq_mul]
    simp [freq,neg_div]
  simp_rw [hw]
  have hz : ∫ x in (1/2:ℝ)..(-1/2+A), wave (-freq A n) x * f x = 0 := by
    rw [← intervalIntegral.integral_zero (a := (1/2:ℝ)) (b := (-1/2+A))]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : (1/2:ℝ) ≤ -1/2+A)] at hx
    dsimp only
    rw [d.off x (hx.1.trans (le_abs_self _)),mul_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (h.intervalIntegrable (-1/2) (1/2)) (h.intervalIntegrable (1/2) (-1/2+A)),hz,add_zero]

theorem Window.reconstruction (d : Window f M) (hA : 1 ≤ A)
    (hx : x ∈ Ioc (-1/2) (-1/2 + A)) :
    HasSum (fun n => wave (freq A n) x * sample A f n) (f x) := by
  let _ : Fact (0 < A) := ⟨zero_lt_one.trans_le hA⟩
  let v : C(AddCircle A,ℂ) := ⟨AddCircle.liftIoc A (-1/2) f,
    AddCircle.liftIoc_continuous (d.ends hA) d.cont.continuousOn⟩
  have he : fourierCoeff (v : AddCircle A → ℂ) = sample A f := funext (d.coefficient hA)
  have hs := has_pointwise_sum_fourier_series_of_summable (f := v)
    (he.symm ▸ d.summable hA) (x : AddCircle A)
  rw [show v (x : AddCircle A) = f x from AddCircle.liftIoc_coe_apply hx] at hs
  simp_rw [he,freq_wave,smul_eq_mul] at hs
  simp_rw [mul_comm (wave _ _)]
  exact hs

end Renormalization
end
end ANNS.ChapterIII.Dynamics
