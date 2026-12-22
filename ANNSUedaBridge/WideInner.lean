module

public import ANNSUedaBridge.WideModes

/-! # ANNS III.3.11. Decay inside the strip as a function of distance to the boundary. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem Wide.interior_mode (a : Wide V F θ r) (h : 1 ≤ r)
    (v : 1 ≤ d) (hz : z ∈ band (r-d)) (u : l ≠ 0) :
    ‖modeAt (motion F θ) l z‖ ≤
      8*r*Real.exp (1-2*Real.pi*d) * decay 1 l := by
  rw [modeAt,norm_mul,wv_norm,mul_assoc (8*r),decay,← Real.exp_add]
  apply exp_split (norm_nonneg _) (a.coeff_decay h u)
  obtain ⟨b,c⟩ := abs_le.mp (show |z.im| ≤ r-d from hz)
  have g : 1 ≤ |(l:ℝ)| := by
    have w : (1:ℤ) ≤ |l| := Int.one_le_abs u
    exact_mod_cast w
  have t : 0 ≤ 2*Real.pi*d-1 := by
    nlinarith [Real.pi_gt_three]
  have j := mul_nonneg t (sub_nonneg.mpr g)
  have s : -(2*Real.pi*l)*z.im ≤ 2*Real.pi*|(l:ℝ)| * (r-d) := by
    rcases le_total 0 (l:ℝ) with m|m
    · rw [abs_of_nonneg m]
      linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*Real.pi*l)]
    rw [abs_of_nonpos m]
    linarith only [mul_le_mul_of_nonpos_left c
      (mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2*Real.pi) m)]
  linarith only [s,j]

theorem decay_one : ∑' n, decay 1 n ≤ 3 := by
  rw [(decay_sum zero_lt_one).tsum_eq]
  have h : 1 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp 1]
  linarith [div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) zero_lt_one h]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
