module

public import ANNS.ChapterIII.HardyDiscTail

/-! # ANNS III.1.24. The Taylor series of the divided tail -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical

open Oka.Preparation
variable {r : ℝ} {f : W Unit → ℂ}

theorem divide_power (n : ℕ) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) :
    (Function.swap dslope (0 : ℂ))^[n] (fun w ↦ w^n * g w) = g := by
  induction n with
  | zero => simp only [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    have hd : DifferentiableAt ℂ (fun w ↦ w^n * g w) 0 :=
      ((analyticAt_id.pow n).mul hg).differentiableAt
    have he : Function.swap dslope (0 : ℂ) (fun w ↦ w^(n+1) * g w) = fun w ↦ w^n * g w := by
      simp only [pow_succ',mul_assoc]
      exact funext (dslope_mul_coordinate _ hd)
    exact (congrArg ((Function.swap dslope (0 : ℂ))^[n]) he).trans ih

theorem divided_mul (n : ℕ) (hf : AnalyticAt ℂ f 0) (v : W Unit) :
    divided (fun w ↦ (line.symm w)^n * f w) n v = f v := by
  have hh : AnalyticAt ℂ (f ∘ line) 0 := hf.comp_of_eq (line.analyticAt _) (map_zero _)
  have e : (fun w ↦ (line.symm w)^n * f w) ∘ line = fun z ↦ z^n * (f ∘ line) z := by
    funext z
    simp only [Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]
  rw [divided,e,divide_power n hh,Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]

theorem taylor_hasSum (hr : 0 ≤ r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r))
    {v : W Unit} (hv : ‖v‖ ≤ r) :
    HasSum (fun k ↦ taylor f k * (line.symm v)^k) (f v) := by
  obtain ⟨P,hP⟩ := hf _ (mem_closedBall_self hr)
  simpa only [block_one,← taylor_coeff hP] using hasSum_blocks hf hP hv

theorem taylor_energy (hr : 0 < r) (hf : AnalyticOnNhd ℂ f (closedBall 0 r)) :
    energy r f = 2 * Real.pi * r * ∑' k : ℕ, ‖taylor f k‖^2 * r^(2*k) := by
  obtain ⟨P,hP⟩ := hf _ (mem_closedBall_self hr.le)
  simpa only [← taylor_coeff hP] using energy_series_one hr hf hP

end ANNS.ChapterIII.Hardy
