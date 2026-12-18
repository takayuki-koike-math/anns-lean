module

public import ANNS.ChapterIII.PshAffineLines

/-! # ANNS III.2.88. Rescaling disk submeans at the center with all lower truncations, including the value minus infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Slice

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {f g : E → WithBot ℝ} {x a v : E} {z : ℂ} {r : ℝ} {n : ℕ}

variable {u w : ℂ → WithBot ℝ} {c : ℂ} {R : ℝ}

theorem circle_dilation (hc : 0 < R) (g : ℂ → ℝ) (r : ℝ) :
    circleAverage (fun z ↦ g (c + (R : ℂ) * z)) 0 (r/R) = circleAverage g c r := by
  simp only [circleAverage_def,circleMap]
  congr 2
  funext θ
  apply congrArg g
  push_cast
  have h : (R : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  field_simp
  simp

theorem small_mean (hc : 0 < R) (hw : SubharmonicOn w (ball 0 1))
    (he : ∀ z ∈ ball (0 : ℂ) 1,w z = u (c + (R : ℂ) * z)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b : ℝ,
      u c ≤ (↑(circleAverage (clip b u) c r) : WithBot ℝ) := by
  have h0 : w 0 = u c := by simpa using he 0 (mem_ball_self one_pos)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hc)]
    with r hr hr'
  have hp := div_pos (show 0 < r from hr) hc
  have hd : closedBall (0 : ℂ) (r/R) ⊆ ball 0 1 :=
    closedBall_subset_ball ((div_lt_one hc).mpr hr')
  intro b
  have hav : circleAverage (clip b w) 0 (r/R) = circleAverage (clip b u) c r := by
    rw [← circle_dilation hc (clip b u) r]
    apply circleAverage_congr_sphere
    rw [abs_of_pos hp]
    intro z hz
    simp only [clip,he z (hd (sphere_subset_closedBall hz))]
  rw [← hav,← h0]
  exact (le_clip b w 0).trans (WithBot.coe_le_coe.mpr (hw.circle hp hd b))

end ANNS.ChapterIII.Plurisubharmonic.Slice
