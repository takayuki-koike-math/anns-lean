module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # A smooth maximum which preserves the Lipschitz constant

Monotonicity and diagonal translation suffice. No derivative estimate for the logarithm is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Topology
open scoped ContDiff

namespace ANNS.SmoothLipschitz
open Real

def soft (d x y : ℝ) := d * log (exp (x/d) + exp (y/d))

variable {d x y x' y' : ℝ}

theorem soft_mono (hd : 0 < d) (hx : x ≤ x') (hy : y ≤ y') :
    soft d x y ≤ soft d x' y' := by
  apply mul_le_mul_of_nonneg_left _ hd.le
  apply Real.log_le_log (by positivity)
  gcongr

theorem soft_shift (hd : 0 < d) (x y z : ℝ) :
    soft d (x+z) (y+z) = soft d x y + z := by
  unfold soft
  rw [add_div,add_div,Real.exp_add,Real.exp_add,← add_mul,
    Real.log_mul (by positivity) (by positivity),Real.log_exp,mul_add,mul_div_cancel₀ _ hd.ne']

theorem soft_bounds (hd : 0 < d) (x y : ℝ) :
    max x y ≤ soft d x y ∧ soft d x y ≤ max x y + d * log 2 := by
  constructor
  · simp only [max_le_iff]
    constructor
    · have h := mul_le_mul_of_nonneg_left
        (Real.log_le_log (Real.exp_pos (x/d)) (le_add_of_nonneg_right (Real.exp_pos (y/d)).le)) hd.le
      rwa [Real.log_exp,mul_div_cancel₀ _ hd.ne'] at h
    · have h := mul_le_mul_of_nonneg_left
        (Real.log_le_log (Real.exp_pos (y/d)) (le_add_of_nonneg_left (Real.exp_pos (x/d)).le)) hd.le
      rwa [Real.log_exp,mul_div_cancel₀ _ hd.ne'] at h
  · refine (soft_mono hd (le_max_left x y) (le_max_right x y)).trans ?_
    simpa [soft,add_comm,one_add_one_eq_two] using (soft_shift hd 0 0 (max x y)).le

end ANNS.SmoothLipschitz
