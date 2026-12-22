module

public import ANNSUedaBridge.CollarFactor

/-! # ANNS III.3.12. Uniform bounds in the exponential coordinates. -/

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
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


theorem scale_size : ‖scale‖ = 2 * Real.pi := by
  rw [scale,norm_neg,norm_mul,norm_mul,norm_I,norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    Complex.norm_ofNat,mul_one]

theorem scale_le : ‖scale‖ ≤ 8 := by rw [scale_size]; linarith [Real.pi_lt_four]
theorem scale_ge : 1 ≤ ‖scale‖ := by rw [scale_size]; linarith [Real.pi_gt_three]

theorem spiral_small (h : ‖z‖ ≤ 1/8) : ‖spiral z - 1‖ ≤ 16*‖z‖ := by
  rw [spiral_exp]
  have b : ‖-scale*z‖ ≤ 8*‖z‖ := by rw [norm_mul,norm_neg]; gcongr; exact scale_le
  exact (norm_exp_sub_one_le (b.trans (by linarith))).trans (by linarith)

theorem deck_small (hA : 1 ≤ A) (h : ‖z‖ ≤ 1/8) :
    ‖deck A z - 1‖ ≤ 16*‖z‖ := by
  have b : ‖z/(A:ℂ)‖ ≤ ‖z‖ := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le hA)]
    exact div_le_self (norm_nonneg _) hA
  exact (spiral_small (b.trans h)).trans (by linarith)

/-- An absolute upper bound, deliberately coarse for small A. -/
def factor : ℝ := 128 * (Real.exp 64 + 1)
theorem factor_ge : 1 ≤ factor := by unfold factor; linarith [Real.exp_pos 64]
theorem factor_pos : 0 < factor := zero_lt_one.trans_le factor_ge

theorem deck_difference (hA : 1 ≤ A) (h : ‖z‖ ≤ 8) :
    ‖deck A z-1‖ ≤ factor/A := by
  have ha := zero_lt_one.trans_le hA
  have b : ‖z/(A:ℂ)‖ ≤ 8/A := by
    rw [norm_div,norm_real,Real.norm_eq_abs,abs_of_pos ha]
    gcongr
  rcases le_or_gt 64 A with h' | h'
  · have ht := spiral_small (b.trans (by rw [div_le_iff₀ ha]; linarith))
    refine ht.trans ?_
    rw [le_div_iff₀ ha]
    rw [le_div_iff₀ ha] at b
    unfold factor
    linarith [Real.exp_pos 64]
  have hb : ‖-scale*(z/(A:ℂ))‖ ≤ 64 := calc
    ‖-scale*(z/(A:ℂ))‖ ≤ 8*8 := by
      rw [norm_mul,norm_neg]
      exact mul_le_mul scale_le (b.trans (div_le_self (by norm_num) hA)) (norm_nonneg _) (by norm_num)
    _ = 64 := by norm_num
  have hp : ‖deck A z‖ ≤ Real.exp 64 := by
    rw [deck,spiral_exp,norm_exp]
    exact Real.exp_le_exp.mpr ((re_le_norm _).trans hb)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,le_div_iff₀ ha,factor,mul_comm (128:ℝ)]
  exact mul_le_mul (by linarith) (by linarith) ha.le (by positivity)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
