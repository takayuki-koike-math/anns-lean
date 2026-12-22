module

public import ANNSUedaBridge.CremerFormalScaling

/-! # ANNS III.3.14. Even an unnormalized holomorphic chart on an open disk is impossible. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Schroeder
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension
open scoped ENNReal
variable {θ A r : ℝ} {d j n : ℕ} {μ : ℂ} {p q t : Series} {b : ℕ → ℂ}
  {f g h : ℂ → ℂ} {P : Polynomial ℂ} {H : Germ}
theorem no_open_rotation (a : Normalized P d μ) (u : ‖μ‖ = 1) (b : Aperiodic μ)
    (l : 1 < A) (c : Cremer d A μ)
    (v : AnalyticAt ℂ h 0) (z : h 0 = 0) (s : deriv h 0 ≠ 0) (x : 0 < r) :
    ¬ ∀ w ∈ ball (0:ℂ) r, value P (h w) = h (μ*w) := by
  intro t
  apply no_analytic_coordinate a u b l c
  refine ⟨_,scale_coordinate v z rfl s ?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) x] with w hw
  exact t _ hw
end Schroeder
end
end ANNS.ChapterIII.Dynamics
