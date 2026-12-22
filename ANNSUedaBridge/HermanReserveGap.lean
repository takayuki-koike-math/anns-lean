module

public import ANNSUedaBridge.HermanReserveHigh

/-! # ANNS III.3.11. The physical margin consumes at most half the logarithmic allowance in two periods. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}
  {V W : CircleDeg1Liftˣ} {F G : ℂ → ℂ}
variable {α β ε H : ℝ} {z : ℂ}

theorem HighWidth.margin (a : HighWidth α C r s) (u : α*β ≤ 1/2)
    (v : 0 < β) (l : β < 1) :
    α * (8*(1+β)*Real.log (1+s)) ≤ 16 + 8*(α+1/2)*Real.log (1+r) := by
  have p := a.pos
  have b := mul_le_mul_of_nonneg_left a.log (by positivity : 0 ≤ α*(8*(1+β)))
  have q : α*(1+β)*Real.log α⁻¹ ≤ 2 := by
    rw [mul_right_comm]
    exact (mul_le_mul (scaled_cost p) (by linarith : 1+β ≤ 2) (by positivity) zero_le_one).trans
      (by norm_num)
  have t := mul_le_mul_of_nonneg_right u (Real.log_nonneg (by linarith [a.lower.1] : 1 ≤ 1+r))
  linarith only [b,q,t]

theorem HighWidth.gap (a : HighWidth α C r s) (u : α*β ≤ 1/2)
    (v : 0 < β) (l : β < 1) :
    (C-127) + (Real.log α⁻¹ + Real.log (1+r)) ≤
      padded α r - (α*(padded β s+100) + 10) := by
  unfold padded
  linarith only [a.scaled,a.margin u v l,a.small,
    Real.log_nonneg (by linarith [a.lower.1] : 1 ≤ 1+r)]

theorem padded_cap (p : 0 < β) (l : β < 1) (q : 0 ≤ s) :
    padded β s + 100 ≤ 128*(1+s) := by linarith [(padded_bounds p l q).2]

end Herman
end
end ANNS.ChapterIII.Dynamics
