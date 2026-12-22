module

public import ANNSUedaBridge.CollarParentAction

/-! # ANNS III.3.12. Schwarz estimates on the divided difference. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}
open Transfer
variable {δ η θ : ℝ} {φ ψ : ℂ → ℂ}


theorem schwarz_delta (h : AnalyticOnNhd ℂ H (ball 0 r))
    (b : ∀ z ∈ ball (0:ℂ) r, ‖H z‖ ≤ M) (hz : ‖z‖ < r) :
    ‖H z-H 0‖ ≤ (2*M/r)*‖z‖ := by
  have h₀ : (0:ℂ) ∈ ball 0 r := mem_ball_self ((norm_nonneg z).trans_lt hz)
  have m : MapsTo H (ball 0 r) (closedBall (H 0) (2*M)) := by
    intro w hw
    rw [mem_closedBall,dist_eq_norm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (b _ hw) (b _ h₀))
  simpa only [dist_eq_norm,sub_zero] using dist_le_div_mul_dist_of_mapsTo_ball h.differentiableOn m
    (mem_ball_zero_iff.mpr hz)

theorem dslope_bound (h : AnalyticOnNhd ℂ H (ball 0 r)) (h₀ : H 0 = 0)
    (b : ∀ z ∈ ball (0:ℂ) r, ‖H z‖ ≤ M) (hz : ‖z‖ < r) :
    ‖dslope H 0 z‖ ≤ M/r := by
  have m : MapsTo H (ball 0 r) (closedBall (H 0) M) := by
    rw [h₀]
    exact fun w hw => mem_closedBall_zero_iff.mpr (b _ hw)
  exact norm_dslope_le_div_of_mapsTo_ball h.differentiableOn m (mem_ball_zero_iff.mpr hz)

theorem slope_delta (h : AnalyticOnNhd ℂ H (ball 0 r)) (h₀ : H 0 = 0)
    (b : ∀ z ∈ ball (0:ℂ) r, ‖H z‖ ≤ M) (hz : ‖z‖ < r) :
    ‖dslope H 0 z-deriv H 0‖ ≤ (2*(M/r)/r)*‖z‖ := by
  rw [← dslope_same]
  exact schwarz_delta (fun w hw => (h _ hw).dslope 0)
    (fun w hw => dslope_bound h h₀ b (mem_ball_zero_iff.mp hw)) hz

theorem unit_slope (d : BoundedGerm μ G) (hz : ‖z‖ < 1) :
    ‖dslope G 0 z-μ‖ ≤ 4*‖z‖ := by
  obtain ⟨h,h₀,e,b⟩ := d
  rw [← e]
  have u := slope_delta (h.mono ball_subset_closedBall) h₀
    (fun w hw => b _ (ball_subset_closedBall hw)) hz
  norm_num at u
  exact u

end Renormalization
end
end ANNS.ChapterIII.Dynamics
