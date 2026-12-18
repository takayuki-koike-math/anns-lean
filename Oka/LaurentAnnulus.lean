module

public import Oka.Circle

/-! The positive Cauchy projection on the punctured line is independent of the outer radius. -/

@[expose] public section
noncomputable section
open Set Filter
open scoped Topology Classical
namespace Oka.Grauert.Laurent
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Metric Complex
variable {r R : ℝ} {f : ℂ → ℂ} {z w : ℂ}


theorem annular {g : ℂ → ℂ} (hr : 0 < r) (hle : r ≤ R)
    (hg : ∀ w, r ≤ ‖w‖ → ‖w‖ ≤ R → AnalyticAt ℂ g w) :
    (∮ w in C(0,R), g w) = ∮ w in C(0,r), g w := by
  refine circleIntegral_eq_of_differentiable_on_annulus_off_countable hr hle
    countable_empty ?_ ?_
  · intro w hw
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_lt] at hw
    exact (hg w hw.2 hw.1).continuousAt.continuousWithinAt
  · intro w hw
    have h := hw.1
    simp only [Set.mem_sdiff,mem_closedBall,mem_ball,dist_zero_right,not_le] at h
    exact (hg w h.2.le h.1.le).differentiableAt

/-- Integral on a positively oriented circle, before division by 2πi. -/
def contour (f : ℂ → ℂ) (R : ℝ) (z : ℂ) :=
  ∮ w in C(0,R), (w - z)⁻¹ • f w

def OnPunctured (f : ℂ → ℂ) := ∀ w, w ≠ 0 → AnalyticAt ℂ f w

theorem OnPunctured.independent (hf : OnPunctured f) (hr : ‖z‖ < r)
    (hle : r ≤ R) : contour f R z = contour f r z := by
  apply annular ((norm_nonneg _).trans_lt hr) hle
  intro w hw _
  have h : ‖z‖ < ‖w‖ := hr.trans_le hw
  have he : w ≠ z := fun e => (lt_irrefl ‖z‖) (e ▸ h)
  exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr he)).smul
    (hf w (norm_pos_iff.mp ((norm_nonneg _).trans_lt h)))

abbrev scale : ℂ := 2 * Real.pi * I

def positive (f : ℂ → ℂ) (z : ℂ) := scale⁻¹ * contour f (‖z‖+1) z

theorem OnPunctured.positive_eq (hf : OnPunctured f) (hz : ‖z‖ < R) :
    positive f z = scale⁻¹ * contour f R z := by
  unfold positive
  congr 1
  rcases le_total R (‖z‖+1) with h|h
  · exact hf.independent hz h
  · exact (hf.independent (lt_add_one _) h).symm

end Oka.Grauert.Laurent
