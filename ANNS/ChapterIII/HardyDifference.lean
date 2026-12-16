module

public import ANNS.ChapterIII.HardyDisc
public import Oka.Slope

/-! # ANNS III.1.24. Extension of divided differences across the closed cylinder -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

variable [FiniteDimensional ℂ E]

theorem ySlope_regular_at {F : E × ℂ → ℂ} {x : E} {w : ℂ}
    (h₀ : AnalyticAt ℂ F (x,0)) (hw : AnalyticAt ℂ F (x,w)) :
    AnalyticAt ℂ (ySlope F) (x,w) := by
  by_cases h : w = 0
  · subst w
    obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp (isOpen_analyticAt ℂ F) _ h₀
    have hh : AnalyticOnNhd ℂ F (ball x ε ×ˢ closedBall 0 (ε/2)) := by
      intro p hp
      apply hsub
      rw [mem_ball,Prod.dist_eq]
      exact max_lt hp.1 (lt_of_le_of_lt hp.2 (half_lt_self hε))
    exact analyticOnNhd_ySlope_inner isOpen_ball (half_pos hε) F hh (x,0)
      ⟨mem_ball_self hε,mem_ball_self (half_pos hε)⟩
  · have hb : AnalyticAt ℂ (fun p : E × ℂ ↦ F (p.1,0)) (x,w) :=
      h₀.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl
    have hh : AnalyticAt ℂ (fun p : E × ℂ ↦ (F p - F (p.1,0))/p.2) (x,w) :=
      (hw.sub hb).div analyticAt_snd h
    apply hh.congr
    filter_upwards [continuousAt_snd.eventually_ne h] with p hp
    exact (div_eq_iff hp).mpr (by rw [mul_comm,y_mul_ySlope])

theorem ySlope_regular {F : E × ℂ → ℂ} (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ F (K ×ˢ closedBall 0 r)) (n : ℕ) :
    AnalyticOnNhd ℂ (ySlope^[n] F) (K ×ˢ closedBall 0 r) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro ⟨z,w⟩ hw
    exact ySlope_regular_at (ih _ ⟨hw.1,mem_closedBall_self hr⟩) (ih _ hw)

end ANNS.ChapterIII.Hardy
