module

public import ANNSUedaBridge.WeldingDerivative

/-! # ANNS III.3.11. Holomorphic continuation across a smooth seam. -/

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

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

theorem weld_at
    (l : ∀ᶠ z in 𝓝 x, z ∈ inside → DifferentiableWithinAt ℂ f inside z)
    (r : ∀ᶠ z in 𝓝 x, z ∈ outside → DifferentiableWithinAt ℂ g outside z)
    (v : f =ᶠ[𝓝[rim] x] g) :
    AnalyticAt ℂ (weld f g) x := by
  have w : ∀ᶠ z in 𝓝 x, z ∈ rim → f z = g z := eventually_nhdsWithin_iff.mp v
  have e : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (weld f g) z := by
    filter_upwards [l,r,w.eventually_nhds] with z h t a
    rcases lt_trichotomy ‖z‖ 1 with i|i|i
    · have m : inside ∈ 𝓝 z := (continuous_norm.continuousAt.eventually (gt_mem_nhds i)).mono
        (fun _ u => u.le)
      exact ((h i.le).hasDerivWithinAt.congr (fun _ hy => weld_left _ _ hy)
        (weld_left _ _ i.le)).hasDerivAt m |>.differentiableAt
    · exact (weld_deriv i (eventually_nhdsWithin_iff.mpr a) (h i.le).hasDerivWithinAt
        (t i.ge).hasDerivWithinAt).differentiableAt
    have m : ∀ᶠ y in 𝓝 z, 1 < ‖y‖ :=
      continuous_norm.continuousAt.eventually (lt_mem_nhds i)
    have b : weld f g =ᶠ[𝓝 z] g := m.mono fun _ j => ite_eq_right j.not_ge
    exact ((t i.le).differentiableAt (m.mono fun _ j => j.le)).congr_of_eventuallyEq b
  obtain ⟨s,w,h,u⟩ := _root_.mem_nhds_iff.mp e
  have q : DifferentiableOn ℂ (weld f g) s := fun _ v =>
    (show DifferentiableAt ℂ (weld f g) _ from w v).differentiableWithinAt
  exact q.analyticOnNhd h x u

end Welding
end
end ANNS.ChapterIII.Dynamics
