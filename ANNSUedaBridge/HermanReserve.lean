module

public import ANNSUedaBridge.HermanFiniteCircle

/-! # ANNS III.3.11. A logarithmic reserve in the physical half-width. -/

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

def padded (α r : ℝ) := r + 8*(1+α)*Real.log (1+r)

theorem padded_bounds (p : 0 < α) (l : α < 1) (q : 0 ≤ r) :
    r ≤ padded α r ∧ padded α r ≤ 17*r := by
  have c := Real.log_nonneg (show (1:ℝ) ≤ 1+r by linarith)
  have b : Real.log (1+r) ≤ r := by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1+r)]
  unfold padded
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  nlinarith only [b,mul_le_mul_of_nonneg_right l.le c]

theorem padded_margin : Margin padded := by
  intro r h
  exact ⟨17*r,by linarith,fun _ p q => padded_bounds p q h.le⟩

theorem scaled_cost (p : 0 < α) :
    α * Real.log α⁻¹ ≤ 1 := by
  have l := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr p)) p.le
  rw [mul_sub,mul_inv_cancel₀ p.ne',mul_one] at l
  linarith

theorem digit_pair (p : 0 < α) (l : α < 1) : α * Int.fract α⁻¹ ≤ 1/2 := by
  have b : 1 ≤ α⁻¹ := (one_le_inv₀ p).mpr l.le
  have t : (1:ℤ) ≤ ⌊α⁻¹⌋ := Int.le_floor.mpr (by simpa using b)
  have y : (1:ℝ) ≤ ↑⌊α⁻¹⌋ := by exact_mod_cast t
  have h : 2 * Int.fract α⁻¹ ≤ α⁻¹ := by
    linarith [Int.fract_add_floor α⁻¹,Int.fract_lt_one α⁻¹]
  have u := mul_le_mul_of_nonneg_left h p.le
  rw [mul_inv_cancel₀ p.ne'] at u
  linarith

end Herman
end
end ANNS.ChapterIII.Dynamics
