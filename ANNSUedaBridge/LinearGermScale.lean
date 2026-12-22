module

public import ANNSUedaBridge.DynamicsSiegel

/-! # ANNS III.3.10. Biholomorphic linearizing coordinates with a prescribed derivative. -/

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
open ANNS.ChapterIII.SmallCycles ANNS.ChapterIV.Suspension Asymptotics
variable {μ b c z : ℂ} {θ : ℝ} {f g h k : ℂ → ℂ} {n : ℕ}
/-- A solution of (251) with a specified nonzero derivative at zero. -/
structure WithDerivative (f : ℂ → ℂ) (μ b : ℂ) (h : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ h 0
  zero : h 0 = 0
  first : deriv h 0 = b
  regular : b ≠ 0
  equation : ∀ᶠ z in 𝓝 (0:ℂ), f (h z) = h (μ * z)

theorem withDerivative_one : WithDerivative f μ 1 h ↔ Linearizing f μ h :=
  ⟨fun e => ⟨e.analytic,e.zero,e.first,e.equation⟩,fun e =>
    ⟨e.analytic,e.zero,e.first,one_ne_zero,e.equation⟩⟩

theorem WithDerivative.scale (e : WithDerivative f μ b h) (v : c ≠ 0) :
    WithDerivative f μ (b*c) (fun z => h (c*z)) := by
  have t : Tendsto (fun z => c*z) (𝓝 (0:ℂ)) (𝓝 0) := by
    simpa only [mul_zero] using (show Tendsto (fun z : ℂ => z) (𝓝 0) (𝓝 0) from tendsto_id).const_mul c
  have a : AnalyticAt ℂ h (c*0) := by rw [mul_zero]; exact e.analytic
  refine ⟨a.comp (analyticAt_const.mul analyticAt_id),by rw [mul_zero,e.zero],?_,
    mul_ne_zero e.regular v,?_⟩
  · have p := (hasDerivAt_id' (0:ℂ)).const_mul c
    have u := a.differentiableAt.hasDerivAt.comp (0:ℂ) p
    simpa only [mul_one,mul_zero,e.first,Function.comp_def] using u.deriv
  filter_upwards [t.eventually e.equation] with z u
  rw [u,mul_left_comm μ]
end Schroeder
end
end ANNS.ChapterIII.Dynamics
