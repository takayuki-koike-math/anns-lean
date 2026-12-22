module

public import ANNS.ChapterIII.PerezTurnsHomotopy
public import ANNS.ChapterIII.PerezSecantFamily

/-! # ANNS v1.2, III.3.27. Zero winding of the divided difference of the exterior chart -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
set_option maxHeartbeats 1600000

open Set Filter Function Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics.Perez.Periodic

open ANNS.RootContinuity.Rouche ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {a b : ℝ → ℂ}

/-- Both loops stay in the exterior. Only pointwise distinctness is required. -/
theorem secant_winding (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (ca : Continuous a) (cb : Continuous b)
    (ea : a 1 = a 0) (eb : b 1 = b 0)
    (oa : ∀ t, 1 < ‖a t‖) (ob : ∀ t, 1 < ‖b t‖) (ne : ∀ t, a t ≠ b t) :
    HasTurns (fun t ↦ (h (a t) - h (b t)) / (a t - b t)) 0 := by
  let F (p : ℝ × ℝ) :=
    (scaleAt h (clip p.1) (a p.2) - scaleAt h (clip p.1) (b p.2)) / (a p.2 - b p.2)
  have hc : Continuous F :=
    ((scale_continuous hh hk ca oa).sub (scale_continuous hh hk cb ob)).div
      ((ca.sub cb).comp continuous_snd) (fun p ↦ sub_ne_zero.mpr (ne p.2))
  have hn (p : ℝ × ℝ) : F p ≠ 0 := div_ne_zero
    (sub_ne_zero.mpr (scale_ne hh hk (clip_mem p.1) (oa p.2) (ob p.2) (ne p.2)))
    (sub_ne_zero.mpr (ne p.2))
  have he (s : ℝ) : F (s,1) = F (s,0) := by simp only [F,ea,eb]
  have st : (fun t ↦ F (0,t)) = fun _ ↦ regularPart h 0 := by
    funext t
    simp only [F,clip_zero,scaleAt_zero,← sub_mul]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr (ne t))
  have en : (fun t ↦ F (1,t)) = fun t ↦ (h (a t) - h (b t)) / (a t - b t) := by
    funext t
    simp only [F,clip_one,scaleAt_one h (oa t),scaleAt_one h (ob t)]
  rw [← en]
  apply transport hc hn he
  rw [st]
  exact constant_turns ((hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one))

theorem image_turns (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (ca : Continuous a) (cb : Continuous b)
    (ea : a 1 = a 0) (eb : b 1 = b 0)
    (oa : ∀ t, 1 < ‖a t‖) (ob : ∀ t, 1 < ‖b t‖) (ne : ∀ t, a t ≠ b t)
    (hw : HasTurns (fun t ↦ a t - b t) 1) :
    HasTurns (fun t ↦ h (a t) - h (b t)) 1 := by
  have ht := hw.mul (secant_winding hh hk ca cb ea eb oa ob ne)
  have e (t) := mul_div_cancel₀ (h (a t) - h (b t)) (sub_ne_zero.mpr (ne t))
  simpa only [e] using ht

end ANNS.ChapterIII.Dynamics.Perez.Periodic
