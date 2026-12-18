module

public import ANNS.ChapterIII.RadialKernel

/-! # ANNS III.2.82. Scaling with Haar volume, including the zero-dimensional chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Mollifier

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open ComplexTangent Function TopologicalSpace
open scoped ENNReal Convolution

variable {n : ℕ} {U V : Set (H n)} {x y a : H n} {r s t : ℝ} {f g : H n → ℝ} {u : H n → WithBot ℝ}

def rho (s : ℝ) (x : H n) : ℝ :=
  (s ^ Module.finrank ℝ (H n))⁻¹ * kernel (s⁻¹ • x)

theorem rho_nonneg (hs : 0 < s) (x : H n) : 0 ≤ rho s x :=
  mul_nonneg (by positivity) (kernel_nonneg _)

theorem rho_smooth (s : ℝ) : ContDiff ℝ ∞ (rho (n := n) s) :=
  contDiff_const.mul (kernel_smooth.comp (show ContDiff ℝ ∞ (fun v : H n ↦ s⁻¹ • v) by fun_prop))

theorem rho_zero (hs : 0 < s) (hx : s ≤ ‖x‖) : rho s x = 0 := by
  have h : 1 ≤ ‖s⁻¹ • x‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),le_inv_mul_iff₀ hs,mul_one]
    exact hx
  rw [rho,kernel_zero h,mul_zero]

theorem rho_support (hs : 0 < s) :
    support (rho (n := n) s) ⊆ ball 0 s := by
  intro v hv
  rw [mem_ball,dist_zero_right]
  exact lt_of_not_ge (fun h ↦ hv (rho_zero hs h))

theorem rho_compact (hs : 0 < s) : HasCompactSupport (rho (n := n) s) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (0:H n) s) (isClosed_tsupport _)
    (closure_minimal ((rho_support hs).trans ball_subset_closedBall) isClosed_closedBall)

theorem rho_one (n : ℕ) (hs : 0 < s) : (∫ x : H n, rho s x) = 1 := by
  unfold rho
  rw [integral_const_mul,Measure.integral_comp_inv_smul_of_nonneg volume kernel hs.le,kernel_integral,
    smul_eq_mul, mul_one,inv_mul_cancel₀ (by positivity)]

theorem kernel_unit (n : ℕ) : (∫ v in ball (0 : H n) 1, kernel v) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,kernel_integral]
  intro v hv
  exact kernel_zero (by simpa [mem_ball] using hv)

theorem kernel_upper (v : H n) : kernel v ≤ (mass n)⁻¹ := by
  apply mul_le_of_le_one_right (inv_nonneg.mpr (mass_pos n).le)
  exact profile.le_one

theorem rho_bound (x : H n) (hs : 0 < s) (y : H n) :
    |rho s y| ≤ (mass n)⁻¹ * volume.real (ball (0 : H n) 1) / volume.real (closedBall x s) := by
  have hv := Plurisubharmonic.ball_pos volume (0:H n) zero_lt_one
  rw [abs_of_nonneg (rho_nonneg hs _), Measure.addHaar_real_closedBall volume x hs.le,
    mul_div_mul_right _ _ hv.ne', div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (kernel_upper _) (by positivity)

end ANNS.ChapterIII.Plurisubharmonic.Mollifier
