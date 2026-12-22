module

public import ANNS.ChapterIII.WeightThreeBalls

/-! # ANNS III.2.113. Uniform logarithmic growth on small balls with moving centers, including at poles. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.MetricRegularization

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 5000
open Set Function Filter Topology
open scoped ContDiff Topology Classical
open ANNS.ChapterIII ANNS.OneVariable ANNS.ChapterIII.Plurisubharmonic LelongNumber
open Real InnerProductSpace MeasureTheory Metric

variable {b c r R M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {u : E → WithBot ℝ} {D : Set E} {x y z : E} {A : ℝ}

theorem peak_finite [ProperSpace E] (hu : Psh D u)
    (hd : D ⊆ closure {w | u w ≠ ⊥}) (hr : 0 < r) (hs : closedBall x r ⊆ D) :
    ∃ w ∈ closedBall x r, ∃ b : ℝ, u w = ↑b ∧ ∀ z ∈ closedBall x r, u z ≤ ↑b := by
  have hx := mem_ball_self (x := x) hr
  obtain ⟨v,hv,hf⟩ := _root_.mem_closure_iff.mp (hd (hs (ball_subset_closedBall hx)))
    _ isOpen_ball hx
  obtain ⟨w,hw,hm⟩ := (hu.upper.mono hs).exists_isMaxOn
    ⟨x,ball_subset_closedBall hx⟩ (isCompact_closedBall x r)
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt
    ((bot_lt_iff_ne_bot.mpr (show u v ≠ ⊥ from hf)).trans_le (hm (ball_subset_closedBall hv))))
  exact ⟨w,hw,b,hb.symm,fun _ hz => (hm hz).trans_eq hb.symm⟩

/-- The loss is fixed after choosing the enlargement A. It does not vary with
the radius, the nearby center, or the presence of poles. -/
theorem scale_peak [ProperSpace E] (ho : IsOpen D) (hu : Psh D u)
    (hd : D ⊆ closure {w | u w ≠ ⊥}) (hx : x ∈ D) (ha : 1 ≤ A) :
    ∃ C R : ℝ, 0 ≤ C ∧ 0 < R ∧ ∀ᶠ y in 𝓝 x, ∀ r : ℝ, 0 < r → A*r ≤ R →
      closedBall y (A*r) ⊆ D ∧ ∃ w ∈ closedBall y r, ∃ b : ℝ, u w = ↑b ∧
        ∀ z ∈ closedBall y (A*r), u z ≤ (↑(b + C) : WithBot ℝ) := by
  obtain ⟨R,M,hR⟩ := window hu (ho.mem_nhds hx)
  have hp := half_pos hR.radius
  obtain ⟨z,hz,hf⟩ := _root_.mem_closure_iff.mp (hd hx) _
    isOpen_ball (mem_ball_self (x := x) (half_pos hp))
  obtain ⟨a,he⟩ := WithBot.ne_bot_iff_exists.mp (show u z ≠ ⊥ from hf)
  let c := max 0 ((M-a)/log (2^2) + 1)
  have hc : 0 ≤ c := le_max_left _ _
  have hl : 0 < log (2^2) := log_pos (by norm_num)
  have hk : (↑(M - c * log (2^2)) : WithBot ℝ) < u z := by
    rw [← he,WithBot.coe_lt_coe]
    have hh : (M-a)/log (2^2) < c := (lt_add_one _).trans_le (le_max_right _ _)
    linarith [(div_lt_iff₀ hl).mp hh]
  refine ⟨c * log (A^2),R/2/2,mul_nonneg hc (log_nonneg (one_le_pow₀ ha)),half_pos hp,?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, z ∈ ball y (R/2/2) :=
    (continuousAt_const.dist continuousAt_id).eventually (gt_mem_nhds (mem_ball.mp hz))
  filter_upwards [ball_mem_nhds x hp,hnear] with y hy hyz
  intro r hr hr'
  have hw := hR.move hy
  have hs : r ≤ R/2/2 := (le_mul_of_one_le_left hr.le ha).trans hr'
  have he' := hr'.trans (half_le_self hp.le)
  have hsub : closedBall y (A*r) ⊆ D := (closedBall_subset_closedBall he').trans hw.inside
  obtain ⟨w,hw',b,hb,hmax⟩ := peak_finite hu hd hr
    ((closedBall_subset_closedBall (le_mul_of_one_le_left hr.le ha)).trans hsub)
  exact ⟨hsub,w,hw',b,hb,fun _ h => local_growth ho hu hw hc (ball_subset_closedBall hyz)
    hk hr hs hmax ha he' h⟩

end ANNS.ChapterIII.MetricRegularization
