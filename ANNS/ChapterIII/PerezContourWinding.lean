module

public import ANNS.ChapterIII.PerezTurnsHomotopy
public import ANNS.ChapterIII.PerezSecantFamily

/-! # ANNS v1.2, III.3.27. The outer contour winds once about each point of the compactum -/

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

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {a : ℝ → ℂ} {x : ℂ} {s : ℝ}

theorem centered_winding (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (ca : Continuous a) (ea : a 1 = a 0) (oa : ∀ t, 1 < ‖a t‖)
    (hw : HasTurns a 1) (hx : x ∈ K) : HasTurns (fun t ↦ h (a t) - x) 1 := by
  let F (p : ℝ × ℝ) := scaleAt h (clip p.1) (a p.2) - (clip p.1 : ℂ) * x
  have hc : Continuous F := (scale_continuous hh hk ca oa).sub (by unfold clip; fun_prop)
  have h₀ := (hh.regularPart_unit hk).2 0 (mem_ball_self zero_lt_one)
  have hn (p : ℝ × ℝ) : F p ≠ 0 := by
    unfold F
    by_cases e : clip p.1 = 0
    · rw [e,scaleAt_zero,Complex.ofReal_zero,zero_mul,sub_zero]
      exact mul_ne_zero (norm_pos_iff.mp (zero_lt_one.trans (oa _))) h₀
    rw [scaleAt_eq h e (oa _),← mul_sub]
    apply mul_ne_zero (Complex.ofReal_ne_zero.mpr e)
    have hmem := exterior_ratio hh.toExterior (clip_mem p.1) e (oa p.2)
    exact sub_ne_zero.mpr (fun eq ↦ hh.toExterior.avoids (hh.toExterior.source_iff.mp hmem)
      (eq.symm ▸ hx))
  have he (u : ℝ) : F (u,1) = F (u,0) := by simp only [F,ea]
  have en : (fun t ↦ F (1,t)) = fun t ↦ h (a t) - x := by
    funext t
    simp only [F,clip_one,scaleAt_one h (oa t),Complex.ofReal_one,one_mul]
  rw [← en]
  apply transport hc hn he
  simpa only [F,clip_zero,scaleAt_zero,Complex.ofReal_zero,zero_mul,sub_zero] using
    hw.mul (constant_turns h₀)

/-- The counterclockwise circle parameter uses turns in Chapter I. -/
def ringPath (s : ℝ) (t : ℝ) : ℂ := (s:ℂ) * phase t

theorem ring_continuous (s : ℝ) : Continuous (ringPath s) :=
  continuous_const.mul phase_continuous

theorem ring_loop (s : ℝ) : ringPath s 1 = ringPath s 0 := by simp [ringPath,phase_period]

theorem ring_norm (hs : 1 < s) (t : ℝ) : ‖ringPath s t‖ = s := by
  rw [ringPath,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (zero_lt_one.trans hs)]

theorem ring_outside (hs : 1 < s) (t : ℝ) : 1 < ‖ringPath s t‖ := by rwa [ring_norm hs]

theorem ring_winding (hs : 1 < s) : HasTurns (ringPath s) 1 :=
  (constant_turns (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne')).mul phase_turns

theorem contour_winding (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hs : 1 < s) (hx : x ∈ K) :
    HasTurns (fun t ↦ h (ringPath s t) - x) 1 :=
  centered_winding hh hk (ring_continuous s) (ring_loop s) (ring_outside hs) (ring_winding hs) hx

end ANNS.ChapterIII.Dynamics.Perez.Periodic
