module

public import ANNS.ChapterIII.WeightGrowth
public import ANNS.ChapterIII.LelongLevelClosed

/-! # ANNS III.2.103. Uniform lower barriers below the Lelong threshold and matching upper barriers on the threshold. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.SiuLevels

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open ANNS.ChapterIII.MetricRegularization
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → WithBot ℝ} {D : Set E} {x y z : E} {A : ℝ}

variable [Nontrivial E]

/-- A single strict violation in the large ball persists under perturbations
of the center. The logarithmic three-balls comparison propagates it inwards,
uniformly at all smaller radii. No regularity in the centers is required of u. -/
theorem lower_barrier (h : Valid u x) (hc : number u x < c) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 x, ∀ r : ℝ, 0 < r → r ≤ δ →
      ∃ w ∈ closedBall z r, (↑(c * log (r^2) + B) : WithBot ℝ) < u w := by
  obtain ⟨D,ho,hx,hu,_⟩ := id h
  obtain ⟨R,M,hw⟩ := window hu (ho.mem_nhds hx)
  have hp := half_pos hw.radius
  obtain ⟨y,hy,he,ht⟩ := violation (mt h.iff.mp hc.not_ge) hp M
  have hy' : ∀ᶠ z in 𝓝 x, y ∈ ball z (R/2) :=
    (continuousAt_const.dist continuousAt_id).eventually (gt_mem_nhds (mem_ball.mp hy))
  have hd := half_pos (norm_sub_pos_iff.mpr he)
  have hn : ∀ᶠ z in 𝓝 x, ‖y-x‖/2 < ‖y-z‖ :=
    (continuousAt_const.sub continuousAt_id).norm.eventually
      (lt_mem_nhds (half_lt_self (norm_sub_pos_iff.mpr he)))
  let B := M - c * log ((R/2)^2)
  refine ⟨B,‖y-x‖/2,hd,?_⟩
  filter_upwards [ball_mem_nhds x hp,hy',hn,varying_center he ht] with z hz hyz hd' ht'
  intro r hr hs
  by_contra! hi
  have hw' := hw.move hz
  have hb : ∀ w ∈ closedBall z (R/2), u w ≤ (↑(c * log ((R/2)^2) + B) : WithBot ℝ) := by
    intro w hw''
    rw [show c * log ((R/2)^2) + B = M by unfold B; ring]
    exact hw'.bounded _ hw''
  have hi' := three_balls ho hu hr hw'.inside hi hb (hs.trans hd'.le)
    (mem_ball_iff_norm.mp hyz).le
  apply ht'.not_ge
  exact hi'.trans_eq (congrArg (fun t : ℝ ↦ (t : WithBot ℝ)) (by unfold B logSqDist; ring))

/-- The upper rate is attained, and positivity handles the center of the ball. -/
theorem upper_barrier (h : Valid u x) (hp : 0 < c) (hc : c ≤ number u x) :
    ∃ B δ : ℝ, 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ w ∈ closedBall x r, u w ≤ (↑(c * log (r^2) + B) : WithBot ℝ) := by
  obtain ⟨B,hB⟩ := h.iff.mpr hc
  obtain ⟨δ,hδ,hs⟩ := nhds_basis_closedBall.mem_iff.mp (eventually_nhdsWithin_iff.mp hB)
  refine ⟨B,δ,hδ,?_⟩
  intro r _ hr w hw
  by_cases he : w = x
  · rw [he,pole h (hp.trans_le hc)]
    exact bot_le
  have hi := hs (closedBall_subset_closedBall hr hw) he
  have hd := norm_sub_pos_iff.mpr he
  exact hi.trans (WithBot.coe_le_coe.mpr (add_le_add_left
    (mul_le_mul_of_nonneg_left (log_le_log (sq_pos_of_pos hd)
      (pow_le_pow_left₀ hd.le (mem_closedBall_iff_norm.mp hw) 2)) hp.le) _))

end ANNS.ChapterIII.SiuLevels
