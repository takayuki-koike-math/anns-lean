module

public import ANNSUedaBridge.CremerFormalReverse

/-! # ANNS III.3.14. Normalization from (251), allowing an arbitrary initial derivative. -/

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
theorem scale_coordinate (v : AnalyticAt ℂ h 0) (z : h 0 = 0) {β : ℂ}
    (e : deriv h 0 = β) (s : β ≠ 0)
    (t : ∀ᶠ w in 𝓝 (0:ℂ), f (h w) = h (μ*w)) :
    Linearizing f μ (fun w => h (w/β)) := by
  have y : AnalyticAt ℂ (fun w : ℂ => w/β) 0 := analyticAt_id.div_const
  have j : AnalyticAt ℂ h ((fun w : ℂ => w/β) 0) := by simpa using v
  have c := (j.differentiableAt.hasDerivAt.comp (0:ℂ)
    ((hasDerivAt_id' (0:ℂ)).div_const β)).deriv
  refine ⟨j.comp (f:=fun w : ℂ => w/β) y,by simp [z],?_,?_⟩
  · simpa [Function.comp_def,e,s] using c
  have a : Tendsto (fun w : ℂ => w/β) (𝓝 0) (𝓝 0) := by
    simpa using y.continuousAt.tendsto
  filter_upwards [a.eventually t] with w hw
  rw [mul_div_assoc]
  exact hw
end Schroeder
end
end ANNS.ChapterIII.Dynamics
