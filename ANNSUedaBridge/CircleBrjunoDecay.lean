module

public import ANNSUedaBridge.CircleBrjunoHeight

/-! # ANNS III.3.11. Geometric decay and the additional exponential factor above the cutoff. -/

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


theorem exp_split {a b c : ℝ} (hv : 0 ≤ x) (hb : Real.exp b * x ≤ M) (h : a ≤ b+c) :
    Real.exp a * x ≤ M * Real.exp c := by
  refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) hv).trans ?_
  rw [Real.exp_add,mul_right_comm]
  exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem Signal.vertical_decay (h : Signal F r M) (hd : 0 < d) (hz : z ∈ band (r-d)) (l : ℤ) :
    ‖modeAt F l z‖ ≤ M * Real.exp (-3*d* |(l:ℝ)|) := by
  rw [modeAt,norm_mul,wv_norm]
  have g := abs_le.mp (show |z.im| ≤ r-d from hz)
  have w : 0 ≤ 2*Real.pi-3 := by linarith [Real.pi_gt_three]
  rcases le_total 0 (l:ℝ) with p|p
  · have v : |z.im-d| ≤ r := abs_le.mpr (by constructor <;> linarith)
    apply exp_split (norm_nonneg _) (h.height l v)
    rw [abs_of_nonneg p]
    linarith only [mul_nonneg (mul_nonneg w hd.le) p]
  have v : |z.im+d| ≤ r := abs_le.mpr (by constructor <;> linarith)
  apply exp_split (norm_nonneg _) (h.height l v)
  rw [abs_of_nonpos p]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg w hd.le) p]

theorem Signal.reduced (h : Signal F r M) (hd : 0 < d) (hz : z ∈ band (r-d)) (l : ℤ) :
    ‖modeAt F l z‖ ≤ M * decay d l := by
  apply (h.vertical_decay hd hz l).trans
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  rw [decay,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)

theorem Signal.high (h : Signal F r M) (hd : 0 < d) (hz : z ∈ band (r-d))
    (hl : q ≤ 2*|(l:ℝ)|) :
    ‖modeAt F l z‖ ≤ M * Real.exp (-(d*q)) * decay d l := by
  apply (h.vertical_decay hd hz l).trans
  rw [mul_assoc M,decay,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ h.nonneg
  rw [Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl hd.le]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
