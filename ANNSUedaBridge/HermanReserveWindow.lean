module

public import ANNSUedaBridge.HermanReserveGap

/-! # ANNS III.3.11. Control the input radius and the target height by a common exponential. -/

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

/-- D pays for the size of the input and output windows. The
remaining C−127 of the gap will pay for a prescribed tolerance. -/
structure WindowBound (C α r H D : ℝ) : Prop where
  nonneg : 0 ≤ D
  height : 100 ≤ H
  start : padded α r ≤ 17 * Real.exp D
  finish : H ≤ 128 * Real.exp D
  gap : (C-127) + D ≤ padded α r - (α*H + 10)

theorem HighWidth.window (a : HighWidth α C r s) (u : α*β ≤ 1/2)
    (v : 0 < β) (l : β < 1) :
    WindowBound C α r (padded β s+100) (Real.log α⁻¹ + Real.log (1+r)) := by
  have z : 0 ≤ s := zero_le_one.trans a.lower.2
  have t : Real.exp (Real.log α⁻¹ + Real.log (1+r)) = α⁻¹*(1+r) := by
    rw [Real.exp_add,Real.exp_log (inv_pos.mpr a.pos),Real.exp_log (by linarith [a.lower.1])]
  refine ⟨add_nonneg a.log_pos.le (Real.log_nonneg (by linarith [a.lower.1])),
    by linarith [(padded_bounds v l z).1],?_,?_,a.gap u v l⟩
  · rw [t]
    apply (padded_bounds a.pos a.small a.lower.1.le).2.trans
    have b := le_mul_of_one_le_left (by linarith [a.lower.1] : 0 ≤ 1+r)
      ((one_le_inv₀ a.pos).mpr a.small.le)
    linarith
  rw [t]
  exact (padded_cap v l z).trans (mul_le_mul_of_nonneg_left a.bound (by norm_num))

end Herman
end
end ANNS.ChapterIII.Dynamics
