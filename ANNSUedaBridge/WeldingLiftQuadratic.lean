module

public import ANNSUedaBridge.WeldingLiftObstruction

/-! # ANNS III.3.11. Normalization of the linearizing chart of the actual smooth disk. -/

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
namespace Welding
open Complex CircleKAM Herman _root_.ANNS.ChapterIII.Dynamics.Collar
open scoped ContDiff
variable {θ c x y r : ℝ} {k l u v F G H : ℂ → ℂ} {f : ℝ → ℝ} {d z w : ℂ}
  {g h : Circle ≃ₜ Circle} {T V : CircleDeg1Liftˣ}
open ANNS.ChapterIII.SmallCycles

theorem SmoothDisc.linearizable (a : SmoothDisc θ k) : Quadratic.Linearizable θ := by
  have q : AnalyticAt ℂ k 0 := a.disc.differentiableOn.analyticAt
    (ball_mem_nhds _ zero_lt_one)
  have t : inside ∈ 𝓝 (0:ℂ) := by rw [inside_ball];exact closedBall_mem_nhds _ zero_lt_one
  have j := univalent_deriv q t a.inj
  let c := (deriv k 0)⁻¹
  have p : AnalyticAt ℂ (fun z : ℂ => c*z) 0 := analyticAt_const.mul analyticAt_id
  have b : AnalyticAt ℂ k (c*0) := by rw [mul_zero];exact q
  refine ⟨fun z => k (c*z),b.comp p,by rw [mul_zero,a.zero],?_,?_⟩
  · have v := b.differentiableAt.hasDerivAt.comp 0 ((hasDerivAt_id' (0:ℂ)).const_mul c)
    simpa [Function.comp_def,c,j] using v.deriv
  have w : Tendsto (fun z : ℂ => c*z) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero] using p.continuousAt.tendsto
  filter_upwards [w t] with z i
  rw [a.action.equation _ i,mul_left_comm]

theorem SmoothDisc.brjuno (a : SmoothDisc θ k) : IsBrjuno θ :=
  a.linearizable.brjuno
end Welding
end
end ANNS.ChapterIII.Dynamics
