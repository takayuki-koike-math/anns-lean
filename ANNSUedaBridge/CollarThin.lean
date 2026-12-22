module

public import ANNSUedaBridge.CollarHeight

/-! # ANNS III.3.12. The upper end lands strictly inside half the parent radius. -/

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
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}
variable {Y : ℝ} {Q : ℂ → ℂ}


theorem ScaleRange.deck_small (h : ScaleRange A r) (hz : height A r-1 ≤ z.im) :
    ‖deck A z‖ ≤ 1/100 := by
  refine (h.exp_bound hz).trans ?_
  rw [div_le_iff₀ (mul_pos (by norm_num) diameter_pos)]
  linarith [h.product,diameter_ge]

theorem ScaleRange.factor_lower (h : ScaleRange A r) (hz : height A r-1 ≤ z.im) :
    99/100 ≤ ‖deck A z-1‖ := by
  have e := norm_sub_le (deck A z) (deck A z-1)
  rw [sub_sub_cancel,norm_one] at e
  linarith [h.deck_small hz]

theorem ScaleRange.off (h : ScaleRange A r) (hz : height A r-1 ≤ z.im) :
    deck A z ≠ 1 := sub_ne_zero.mp (norm_pos_iff.mp ((by norm_num : (0:ℝ)<99/100).trans_le
      (h.factor_lower hz)))

theorem ScaleRange.project_norm (h : ScaleRange A r) (hz : height A r-1 ≤ z.im) :
    ‖project A z‖ < r/2 := by
  have hd := diameter_pos
  have ha := h.base
  have hb := h.factor_lower hz
  have ht := h.pos
  rw [project,norm_div,norm_mul,node_norm ha,div_lt_iff₀ (by linarith)]
  refine (mul_le_mul_of_nonneg_left (h.exp_bound hz) (div_pos hd ha).le).trans_lt ?_
  rw [show diameter / A * (A*r/(100*diameter)) = r/100 by field_simp]
  nlinarith

theorem ScaleRange.project_reg (h : ScaleRange A r) (hz : height A r-1 ≤ z.im) :
    AnalyticAt ℂ (project A) z := by
  have p : AnalyticAt ℂ (deck A) z :=
    (show Differentiable ℂ (deck A) from fun w => (deck_deriv _ w).differentiableAt).analyticAt z
  exact (analyticAt_const.mul p).div (p.sub analyticAt_const) (sub_ne_zero.mpr (h.off hz))

end Renormalization
end
end ANNS.ChapterIII.Dynamics
