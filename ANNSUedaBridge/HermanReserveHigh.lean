module

public import ANNSUedaBridge.HermanReserve

/-! # ANNS III.3.11. Rescaling the reserve in the affine regime. -/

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

structure HighWidth (α C r s : ℝ) : Prop where
  pos : 0 < α
  small : α < 1
  cost : 1 ≤ C
  start : Real.log α⁻¹ + C ≤ r
  next : s = α⁻¹ * (r - Real.log α⁻¹ - C + 1)

theorem HighWidth.log_pos (a : HighWidth α C r s) : 0 < Real.log α⁻¹ :=
  Real.log_pos ((one_lt_inv₀ a.pos).mpr a.small)

theorem HighWidth.lower (a : HighWidth α C r s) : 0 < r ∧ 1 ≤ s := by
  have l : 1 ≤ α⁻¹ := (one_le_inv₀ a.pos).mpr a.small.le
  rw [a.next]
  exact ⟨by linarith [a.cost,a.start,a.log_pos],
    one_le_mul_of_one_le_of_one_le l (by linarith [a.start])⟩

theorem HighWidth.scaled (a : HighWidth α C r s) :
    α*s = r - Real.log α⁻¹ - C + 1 := by
  rw [a.next,mul_inv_cancel_left₀ a.pos.ne']

theorem HighWidth.bound (a : HighWidth α C r s) :
    1+s ≤ α⁻¹ * (1+r) := by
  rw [← div_eq_inv_mul,le_div_iff₀ a.pos]
  linarith only [a.scaled,a.cost,a.log_pos,a.small]

theorem HighWidth.log (a : HighWidth α C r s) :
    Real.log (1+s) ≤ Real.log α⁻¹ + Real.log (1+r) := by
  have l := Real.log_le_log (by linarith [a.lower.2] : 0 < 1+s) a.bound
  rwa [Real.log_mul (inv_pos.mpr a.pos).ne' (by linarith [a.lower.1])] at l

theorem HighWidth.growth (a : HighWidth α C r s) :
    Growth C (Real.log α⁻¹) r s := by
  apply Growth.of_high a.cost a.log_pos.le a.start
  rw [Real.exp_log (inv_pos.mpr a.pos),← a.next]

end Herman
end
end ANNS.ChapterIII.Dynamics
