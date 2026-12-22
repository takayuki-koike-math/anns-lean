module

public import ANNSUeda.Suspension.PeriodicGerm

/-! # ANNS IV.7. Finite averaging for a periodic holomorphic germ. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
namespace ANNS.ChapterIV.Suspension
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4200


namespace Germ
variable (G : Germ)

def meanSum : ℕ → ℂ → ℂ
  | 0 => fun _ => 0
  | n+1 => fun w => w + G.multiplier⁻¹ * meanSum n (G.e w)

theorem mean_zero (n : ℕ) : G.meanSum n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [meanSum,G.fixed,ih]

theorem mean_analytic (n : ℕ) : AnalyticAt ℂ (G.meanSum n) 0 := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    have ha : AnalyticAt ℂ (G.meanSum n) (G.e 0) := G.fixed.symm ▸ ih
    exact analyticAt_id.add (analyticAt_const.mul (ha.comp (G.regular _ G.zero)))

theorem mean_deriv (n : ℕ) : HasDerivAt (G.meanSum n) (n:ℂ) 0 := by
  induction n with
  | zero => simpa only [Nat.cast_zero,meanSum] using hasDerivAt_const (0:ℂ) (0:ℂ)
  | succ n ih =>
    have h : HasDerivAt (G.meanSum n) (n:ℂ) (G.e 0) := by rw [G.fixed]; exact ih
    have hc := (hasDerivAt_id' (0:ℂ)).add
      ((h.comp 0 (G.regular _ G.zero).differentiableAt.hasDerivAt).const_mul G.multiplier⁻¹)
    have he : 1 + G.multiplier⁻¹ * ((n:ℂ) * deriv G.e 0) = ((n+1:ℕ):ℂ) := by
      change 1 + G.multiplier⁻¹ * ((n:ℂ) * G.multiplier) = _
      rw [mul_comm (n:ℂ),inv_mul_cancel_left₀ G.nonzero,Nat.cast_add,Nat.cast_one,add_comm]
    rw [he] at hc
    exact hc

theorem mean_succ (n : ℕ) (w : ℂ) :
    G.meanSum (n+1) w = G.meanSum n w + G.multiplier⁻¹ ^ n * (G.e : ℂ → ℂ)^[n] w := by
  induction n generalizing w with
  | zero => simp [meanSum]
  | succ n ih =>
    change w + G.multiplier⁻¹ * G.meanSum (n+1) (G.e w) = _
    rw [ih (G.e w),meanSum,pow_succ,Function.iterate_succ_apply]
    ring

theorem mean_identity {n : ℕ} (hm : G.multiplier ^ n = 1) {w : ℂ}
    (he : (G.e : ℂ → ℂ)^[n] w = w) :
    G.meanSum n (G.e w) = G.multiplier * G.meanSum n w := by
  have h := G.mean_succ n w
  rw [meanSum,inv_pow,hm,inv_one,one_mul,he,add_comm _ w] at h
  have e := add_left_cancel h
  rw [← e,mul_inv_cancel_left₀ G.nonzero]

end Germ

end
end ANNS.ChapterIV.Suspension
