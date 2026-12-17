module

public import ANNS.ChapterIII.HartogsLocalBound

/-! # ANNS III.1.18. Separate holomorphicity of the two factors suffices -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {U : Set E} {f : E → ℂ → ℂ} {r R M : ℝ}

theorem at_zero (hR : 0 < R) (hr : 0 < r)
    (hh : ∀ w ∈ ball (0 : ℂ) r, DifferentiableOn ℂ (fun z ↦ f z w) (ball 0 R))
    (hv : ∀ z ∈ ball (0:E) R, DifferentiableOn ℂ (f z) (ball 0 r)) :
    AnalyticAt ℂ (Function.uncurry f) (0,0) := by
  obtain ⟨C,hC⟩ := local_bound hR hr hh hv
  have h1 : ball (0:E) (R/8) ⊆ ball 0 R := ball_subset_ball (by linarith)
  have h2 : ball (0:ℂ) (r/4) ⊆ ball 0 r := ball_subset_ball (by linarith)
  exact bounded_case isOpen_ball (by positivity : 0 < r/4)
    (fun w hw ↦ (hh w (h2 hw)).mono h1) (fun z hz ↦ (hv z (h1 hz)).mono h2)
    hC _ ⟨mem_ball_self (by positivity),mem_ball_self (by positivity)⟩

theorem product {D : Set (E × ℂ)} {F : E × ℂ → ℂ} (hD : IsOpen D)
    (hh : ∀ p ∈ D, DifferentiableAt ℂ (fun z ↦ F (z,p.2)) p.1)
    (hv : ∀ p ∈ D, DifferentiableAt ℂ (fun w ↦ F (p.1,w)) p.2) :
    AnalyticOnNhd ℂ F D := by
  intro p hp
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp hD p hp
  let g (z : E) (w : ℂ) := F (z+p.1,w+p.2)
  have h (z : E) (hz : z ∈ ball 0 r) (w : ℂ) (hw : w ∈ ball 0 r) :
      (z+p.1,w+p.2) ∈ D := by
    apply hs
    rw [mem_ball,Prod.dist_eq]
    simpa only [dist_eq_norm,add_sub_cancel_right,sub_zero] using
      (max_lt (mem_ball.mp hz) (mem_ball.mp hw))
  have h1 (w : ℂ) (hw : w ∈ ball 0 r) :
      DifferentiableOn ℂ (fun z ↦ g z w) (ball (0:E) r) := by
    intro z hz
    exact ((hh _ (h z hz w hw)).comp z (f := fun y ↦ y + p.1)
      (differentiableAt_id.add_const _)).differentiableWithinAt
  have h2 (z : E) (hz : z ∈ ball 0 r) : DifferentiableOn ℂ (g z) (ball (0:ℂ) r) := by
    intro w hw
    exact ((hv _ (h z hz w hw)).comp w (f := fun y ↦ y + p.2)
      (differentiableAt_id.add_const _)).differentiableWithinAt
  have ha := at_zero hr hr h1 h2
  have hc : AnalyticAt ℂ (fun y : E × ℂ ↦ Function.uncurry g (y-p)) p :=
    ha.comp_of_eq (f := fun y ↦ y-p) (analyticAt_id.sub analyticAt_const) (by simp; rfl)
  apply hc.congr
  exact Eventually.of_forall fun y ↦ by simp [Function.uncurry,g]

end ANNS.ChapterIII.Hartogs
