module

public import ANNSUedaBridge.TransferRescale

/-! # ANNS III.3.12. A common radius for the regularity and critical point estimates. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ : ℂ} {f g ρ : ℂ → ℂ} {m n : ℕ}


/-- Data for a rescaling, with explicit constants for use in families. -/
structure Scale (f : ℂ → ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  zero : f 0 = 0
  unit : ‖deriv f 0‖ = 1
  analytic : AnalyticOnNhd ℂ f (closedBall 0 (r*4))
  bound : ∀ z ∈ closedBall (0 : ℂ) (r*4), ‖dslope f 0 z‖ ≤ 2
  diff : ∀ a : ℂ, ‖a‖ ≤ r → ∀ z ∈ ball (0 : ℂ) 4, ∀ w ∈ ball (0 : ℂ) 4,
    ‖deriv f (a*z) - deriv f (a*w)‖ ≤ ‖z-w‖

theorem in_scale (ha : ‖a‖ ≤ r) (hz : z ∈ closedBall 0 4) : a*z ∈ closedBall 0 (r*4) := by
  rw [mem_closedBall_zero_iff,norm_mul]
  exact mul_le_mul ha (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)
    ((norm_nonneg _).trans ha)

theorem scale_of_lipschitz (hr : 0 < r) (hz : f 0 = 0) (hu : ‖deriv f 0‖ = 1)
    (hf : AnalyticOnNhd ℂ f (closedBall 0 (r*4)))
    (hb : ∀ z ∈ closedBall (0 : ℂ) (r*4), ‖dslope f 0 z‖ ≤ 2)
    (hK : 0 ≤ K) (hk : K*r ≤ 1)
    (h : ∀ z ∈ closedBall (0 : ℂ) (r*4), ∀ w ∈ closedBall (0 : ℂ) (r*4),
      ‖deriv f z - deriv f w‖ ≤ K * ‖z - w‖) : Scale f r := by
  refine ⟨hr,hz,hu,hf,hb,?_⟩
  intro a ha z hz' w hw
  refine (h _ (in_scale ha (ball_subset_closedBall hz')) _
    (in_scale ha (ball_subset_closedBall hw))).trans ?_
  rw [← mul_sub,norm_mul,← mul_assoc]
  exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_mul_of_nonneg_left ha hK).trans hk)

end Transfer
end
end ANNS.ChapterIII.Dynamics
