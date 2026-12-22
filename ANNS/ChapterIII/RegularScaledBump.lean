module

public import ANNS.ChapterIII.RegularBumpProfile

/-! # ANNS III.2.96. Cutoff by one ball with an inverse-radius derivative bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterIII ComplexTangent ComplexGeometry Metric Set Filter Function
open scoped Topology ContDiff Manifold
variable {n k : ℕ} {c x : H n} {r : ℝ}
variable {ι : Type}

def dilation (c : H n) (r : ℝ) : H n → H n := r⁻¹ • (fun y => id y - c)

theorem dilation_smooth : ContDiff ℝ ∞ (dilation c r) :=
  ((contDiff_id (E := H n) (𝕜 := ℝ)).sub (contDiff_const (c := c))).const_smul r⁻¹

theorem dilation_norm (hr : 0 < r) (x : H n) :
    ‖dilation c r x‖ = dist x c / r := by
  rw [dilation,Pi.smul_apply,id_eq,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    dist_eq_norm,div_eq_mul_inv,mul_comm]

theorem dilation_fderiv (hr : 0 < r) (x : H n) :
    ‖fderiv ℝ (dilation c r) x‖ ≤ r⁻¹ := by
  have h : DifferentiableAt ℝ (fun y => id y - c) x := differentiableAt_id.sub_const _
  rw [dilation, fderiv_const_smul h, fderiv_sub_const (f := id), fderiv_id, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  exact mul_le_of_le_one_right (inv_nonneg.mpr hr.le) ContinuousLinearMap.norm_id_le

/-- Remove the open ball, leaving the complement of the double ball fixed. -/
def screen (c : H n) (r : ℝ) := outsideUnit ∘ dilation c r

theorem screen_smooth : ContDiff ℝ ∞ (screen c r) := outside_smooth.comp dilation_smooth

theorem screen_norm (c : H n) (r : ℝ) (x : H n) : ‖screen c r x‖ ≤ 1 :=
  outside_norm _

theorem screen_zero (hr : 0 < r) (hx : x ∈ ball c r) : screen c r x = 0 := by
  apply outside_small
  rw [dilation_norm hr,div_le_one hr]
  exact (mem_ball.mp hx).le

theorem screen_one (hr : 0 < r) (hx : x ∉ closedBall c (2*r)) :
    screen c r =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
  apply outside_far
  rw [dilation_norm hr,le_div_iff₀ hr]
  exact (lt_of_not_ge (mt mem_closedBall.mpr hy)).le

theorem screen_bound {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ z : H n, ‖fderiv ℝ outsideUnit z‖ ≤ C) (hr : 0 < r) (x : H n) :
    ‖fderiv ℝ (screen c r) x‖ ≤ C * r⁻¹ := by
  rw [screen,fderiv_comp x (outside_smooth.differentiable (by simp) _)
    (dilation_smooth.differentiable (by simp) _)]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hb _) (dilation_fderiv hr x) (norm_nonneg _) hc)

end ANNS.ChapterIII.RegularIntegration

