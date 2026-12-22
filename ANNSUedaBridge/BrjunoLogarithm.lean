module

public import ANNSUedaBridge.BrjunoPolynomial

/-! # ANNS III.3.11. Summable control of the individual terms of (255). -/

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

namespace Brjuno
open Schroeder SmallCycles
variable {θ : ℝ} {k n m i j N : ℕ}

theorem log_root {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h : 0 < x := zero_lt_one.trans_le hx
  have t := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr h)
  rw [Real.log_sqrt h.le] at t
  linarith

theorem weight_bound {C τ : ℝ} (h : Irrational θ) (hc : 0 < C) (ht : 1 < τ)
    (b : ∀ n : ℕ, 0 < n → ∀ m : ℤ, C / (n:ℝ)^τ ≤ |n*θ - m|) (n : ℕ) :
    weight (denoms θ) n ≤ (2*τ + |Real.log C|) * (2 * (5/6:ℝ)^n) := by
  let K := 2 * τ + |Real.log C|
  have tp := zero_lt_one.trans ht
  have hp : 0 ≤ K := by unfold K; positivity
  have q := den_pos θ n
  have u := den_one θ n
  have v : 1 ≤ Real.sqrt (denoms θ n) := Real.one_le_sqrt.mpr u
  have hh : Real.log (denoms θ (n+1)) ≤ K * Real.sqrt (denoms θ n) := by
    apply (log_step h hc b n).trans
    have t := mul_le_mul_of_nonneg_left (log_root u) tp.le
    have r := (neg_le_abs (Real.log C)).trans (le_mul_of_one_le_right (abs_nonneg _) v)
    dsimp [K]
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inverse_root h n) hp)
  rw [weight,div_le_iff₀ q,mul_assoc]
  refine hh.trans_eq ?_
  have rt := Real.sqrt_pos.mpr q
  congr 1
  rw [← Real.sq_sqrt q.le,Real.sqrt_sq rt.le,sq,inv_mul_cancel_left₀ rt.ne']

end Brjuno
end
end ANNS.ChapterIII.Dynamics
