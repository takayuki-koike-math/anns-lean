module

public import ANNS.ChapterIII.UnitEstimate
public import ANNS.ChapterIII.GradientControl

/-! # ANNS III.2.57. Gradient inequality for a monomial times a nonvanishing analytic function -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Monomial

variable (p : Fin n → ℕ) (z : H n) (j : Fin n)

variable {u F : H n → ℂ}

theorem small_error (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0) :
    ∀ᶠ z in 𝓝 (0 : H n), 2 * ‖fderiv ℂ u z‖ * ‖z‖ ≤ ‖u z‖ := by
  have hd : ContinuousAt (fun x ↦ 2 * ‖fderiv ℂ u x‖ * ‖x‖) 0 :=
    (continuousAt_const.mul hu.fderiv.continuousAt.norm).mul continuousAt_id.norm
  have h₀ : 2 * ‖fderiv ℂ u 0‖ * ‖(0 : H n)‖ < ‖u 0‖ := by
    rw [norm_zero,mul_zero]
    exact norm_pos_iff.mpr hn
  exact (hd.eventually_lt hu.continuousAt.norm h₀).mono fun _ h ↦ h.le

theorem gradient (hu : AnalyticAt ℂ u 0) (hn : u 0 ≠ 0)
    (hf : AnalyticAt ℂ F 0) (hz : F 0 = 0) (h : ∀ᶠ x in 𝓝 0, F x = u x * value p x) :
    Estimate (𝓝 0) (fun z ↦ ‖F z‖) (fun z ↦ ‖fderiv ℂ F z‖) := by
  have hp : value p 0 = 0 := (mul_eq_zero.mp (h.self_of_nhds.symm.trans hz)).resolve_left hn
  let b := ‖u 0‖ / 2
  have hb : 0 < b := half_pos (norm_pos_iff.mpr hn)
  have hnear := hu.continuousAt.norm.eventually (Ioi_mem_nhds
    (show b < ‖u 0‖ from half_lt_self (norm_pos_iff.mpr hn)))
  let D := degree p
  refine ⟨exponent D,between (degree_pos p hp),2 * b⁻¹ ^ (((D+1 : ℕ) : ℝ)⁻¹),by positivity,?_⟩
  filter_upwards [h.eventually_nhds,hu.eventually_analyticAt,hf.eventually_analyticAt,
    small_error hu hn,hnear,Metric.ball_mem_nhds (0 : H n) zero_lt_one] with x hx hu' hf' ha he hnorm
  obtain ⟨i,hi,hm⟩ := min_coord p x hp
  have hle : ‖x i‖ ≤ 1 := (norm_le_pi_norm x i).trans (by simpa using
    (Metric.mem_ball.mp hnorm).le)
  have hv : ‖x i‖^D ≤ b⁻¹ * ‖F x‖ := by
    rw [le_inv_mul_iff₀ hb,hx.self_of_nhds,norm_mul]
    exact mul_le_mul (show b ≤ ‖u x‖ from le_of_lt he) hm (by positivity) (norm_nonneg _)
  exact power_estimate (degree_pos p hp) (norm_nonneg _) (norm_nonneg _) (inv_pos.mpr hb)
    (norm_nonneg _) hle hv (slope_bound p x i hu'.differentiableAt hf'.differentiableAt hx ha hi)

end Monomial

end ANNS.ChapterIII.Gradient
