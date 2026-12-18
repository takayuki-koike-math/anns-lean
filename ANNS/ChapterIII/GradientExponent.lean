module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ANNS.ChapterIII.ComplexTangent

/-! # ANNS III.2.57. Strictly sublinear exponents from an integral monomial order -/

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

def exponent (m : ℕ) : ℝ := 1 - ((m+1 : ℕ) : ℝ)⁻¹

theorem between (hm : 0 < m) : exponent m ∈ Ioo (0 : ℝ) 1 := by
  have h : 1 < ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_lt_succ hm
  exact ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ h),sub_lt_self _ (by positivity)⟩

theorem power_estimate {x y r C : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hc : 0 < C) (hr : 0 ≤ r) (hu : r ≤ 1)
    (hv : r^m ≤ C * x) (hb : x ≤ 2 * y * r) :
    x ^ exponent m ≤ 2 * C ^ (((m+1 : ℕ) : ℝ)⁻¹) * y := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he,Real.zero_rpow (between hm).1.ne']
    positivity
  let q := ((m+1 : ℕ) : ℝ)⁻¹
  have hpow : r^(m+1) ≤ C * x := by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg hr _) hu).trans hv
  have hq : r ≤ C^q * x^q := by
    have hl := Real.rpow_le_rpow (pow_nonneg hr (m+1)) hpow (show 0 ≤ q by unfold q; positivity)
    rwa [Real.mul_rpow hc.le hp.le,Real.pow_rpow_inv_natCast hr (Nat.succ_ne_zero m)] at hl
  rw [exponent,Real.rpow_sub hp,Real.rpow_one]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hp q)).mpr
  calc
    _ ≤ 2 * y * (C^q * x^q) := hb.trans (by gcongr)
    _ = _ := by unfold q; ring

end ANNS.ChapterIII.Gradient
