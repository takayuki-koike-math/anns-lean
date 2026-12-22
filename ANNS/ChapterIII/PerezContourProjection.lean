module

public import ANNS.ChapterIII.PerezContourWinding

/-! # ANNS v1.2, III.3.27. Radial retraction on the exterior disk -/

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

variable {s : ℝ} {z : ℂ}

/-- Radially project to the closed exterior collar. -/
def capRadius (s : ℝ) (z : ℂ) : ℂ := (min 1 (s / ‖z‖) : ℝ) * z

theorem cap_eq (hz : 1 < ‖z‖) (hs : ‖z‖ ≤ s) : capRadius s z = z := by
  have hp := zero_lt_one.trans hz
  rw [capRadius,min_eq_left ((one_le_div hp).mpr hs),Complex.ofReal_one,one_mul]

theorem cap_continuous (s : ℝ) (hz : 1 < ‖z‖) : ContinuousAt (capRadius s) z := by
  have hn : ‖z‖ ≠ 0 := (zero_lt_one.trans hz).ne'
  unfold capRadius
  fun_prop (disch := assumption)

theorem cap_norm (hs : 1 < s) (hz : 1 < ‖z‖) : ‖capRadius s z‖ = min ‖z‖ s := by
  rcases le_total ‖z‖ s with e|e
  · rw [cap_eq hz e,min_eq_left e]
  have hp := zero_lt_one.trans hz
  rw [capRadius,min_eq_right ((div_le_one hp).mpr e),norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (div_pos (zero_lt_one.trans hs) hp),div_mul_cancel₀ _ hp.ne',
    min_eq_right e]

theorem cap_outside (hs : 1 < s) (hz : 1 < ‖z‖) : 1 < ‖capRadius s z‖ := by
  rw [cap_norm hs hz]
  exact lt_min hz hs

end ANNS.ChapterIII.Dynamics.Perez.Periodic
