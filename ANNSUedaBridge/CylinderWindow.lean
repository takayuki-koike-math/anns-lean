module

public import ANNSUedaBridge.CylinderCoefficientBound

/-! # ANNS III.3.12. Integration by parts for a single horizontal window. -/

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

def window (k : ℝ) (f : ℝ → ℂ) := ∫ x in (-1/2:ℝ)..1/2, wave (-k) x * f x

theorem window_bound (hf : ∀ x, ‖f x‖ ≤ M) (k : ℝ) : ‖window k f‖ ≤ M := by
  unfold window
  have h : ∀ x ∈ uIoc (-1/2:ℝ) (1/2), ‖wave (-k) x * f x‖ ≤ M :=
    fun x _ => by simpa [norm_mul,wave_norm] using hf x
  exact (intervalIntegral.norm_integral_le_of_norm_le_const h).trans_eq (by norm_num)

theorem window_deriv (k : ℝ) (h : ∀ x, HasDerivAt f (g x) x) (hg : Continuous g)
    (hl : f (-1/2) = 0) (hr : f (1/2) = 0) :
    window k g = (I*k) * window k f := by
  have hw := continuous_iff_continuousAt.mpr fun x => (wave_deriv (-k) x).continuousAt
  have t := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (-1/2:ℝ)) (b := 1/2)
    (fun x _ => wave_deriv (-k) x) (fun x _ => h x)
    ((hw.mul continuous_const).intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  rw [hr,hl,mul_zero,mul_zero,sub_zero,zero_sub] at t
  rw [window,window,t,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro x _
  rw [ofReal_neg]
  ring

theorem window_second (k : ℝ) (hd : ∀ x, HasDerivAt f (g x) x)
    (he : ∀ x, HasDerivAt g (h x) x) (hh : Continuous h)
    (hf : ∀ x, 1/2 ≤ |x| → f x = 0) (hg : ∀ x, 1/2 ≤ |x| → g x = 0) :
    ‖window k h‖ = |k|^2 * ‖window k f‖ := by
  have hc := continuous_iff_continuousAt.mpr fun x => (he x).continuousAt
  rw [window_deriv k he hh (hg _ (by norm_num)) (hg _ (by norm_num)),
    window_deriv k hd hc (hf _ (by norm_num)) (hf _ (by norm_num))]
  simp only [norm_mul,norm_I,norm_real,Real.norm_eq_abs,one_mul,pow_two,mul_assoc]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
