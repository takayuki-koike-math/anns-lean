module

public import ANNS.ChapterIII.GradientInequality
public import Mathlib.Analysis.Calculus.MeanValue

/-! # ANNS III.2.57. The gradient cannot be bounded by the function on a smooth analytic parametrization through a zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2130000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.GradientGraph

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Set Function Filter Topology Metric
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ComplexTangent
variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F : E → ℂ} {p : E} {C : ℝ} {g : V → E} {b : V} {Z : Set E}

/-- An elementary uniqueness estimate. At a maximum on a small ball the
mean value inequality forces that maximum to vanish. -/
theorem zero_near [FiniteDimensional ℂ E] (hF : AnalyticAt ℂ F p) (hz : F p = 0)
    (hc : 0 < C) (hb : ∀ᶠ x in 𝓝 p, ‖fderiv ℂ F x‖ ≤ C * ‖F x‖) :
    ∀ᶠ x in 𝓝 p, F x = 0 := by
  have hu : ∀ᶠ x in 𝓝 p, C * ‖x-p‖ < 1 :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp ((hF.eventually_analyticAt.and hb).and hu)
  have hd (x : E) (hx : x ∈ closedBall p r) : DifferentiableAt ℂ F x :=
    (h hx).1.1.differentiableAt
  obtain ⟨y,hy,hm⟩ := (isCompact_closedBall p r).exists_isMaxOn
    ⟨p,mem_closedBall_self hr.le⟩ (f := fun x => ‖F x‖)
    (fun x hx => (hd x hx).continuousAt.norm.continuousWithinAt)
  have he : ‖F y - F p‖ ≤ C * ‖F y‖ * ‖y-p‖ :=
    (convex_closedBall p r).norm_image_sub_le_of_norm_fderiv_le hd
      (fun x hx => (h hx).1.2.trans (mul_le_mul_of_nonneg_left (hm hx) hc.le))
      (mem_closedBall_self hr.le) hy
  rw [hz,sub_zero,mul_right_comm] at he
  have he' : F y = 0 := by
    by_contra hn
    exact he.not_gt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn) (h hy).2)
  filter_upwards [closedBall_mem_nhds p hr] with x hx
  apply norm_eq_zero.mp
  exact le_antisymm ((hm hx).trans_eq (by simp [he'])) (norm_nonneg _)

theorem zero_on_chart [CompleteSpace E] [FiniteDimensional ℂ V] (hF : AnalyticAt ℂ F p) (hz : F p = 0)
    (hc : 0 < C) (hb : ∀ᶠ x in 𝓝 p, x ∈ Z → ‖fderiv ℂ F x‖ ≤ C * ‖F x‖)
    (hg : AnalyticAt ℂ g b) (hp : g b = p) (hi : ∀ᶠ y in 𝓝 b, g y ∈ Z) :
    ∀ᶠ y in 𝓝 b, F (g y) = 0 := by
  subst p
  let B := ‖fderiv ℂ g b‖ + 1
  have hB : 0 < B := by unfold B; positivity
  apply zero_near (hF.comp hg) hz (mul_pos hc hB)
  filter_upwards [hg.continuousAt.eventually (hF.eventually_analyticAt.and hb),
    hg.eventually_analyticAt,hi,hg.fderiv.continuousAt.norm.eventually
    (gt_mem_nhds (lt_add_one ‖fderiv ℂ g b‖))] with y hy hd he hn
  rw [fderiv_comp y hy.1.differentiableAt hd.differentiableAt,mul_right_comm C]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul (hy.2 he) hn.le (norm_nonneg _) (by positivity))

end ANNS.ChapterIII.GradientGraph

