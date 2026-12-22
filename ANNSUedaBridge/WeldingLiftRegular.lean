module

public import ANNSUedaBridge.WeldingLiftCoordinate

/-! # ANNS III.3.11. Smoothness of the lift of a smooth trace. -/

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
theorem SmoothTrace.contDiff_lift (s : SmoothTrace g) (hf : Continuous f)
    (e : ∀ t, proj (f t) = g (proj t)) : ContDiff ℝ ∞ f := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let v (y : ℝ) := (g (proj y):ℂ) / proj (f x)
  have a : ContDiffAt ℝ ∞ v x := (show ContDiff ℝ ∞
    (fun t => (g (proj t):ℂ)) from s).contDiffAt.div_const _
  have b : v x ∈ slitPlane := by
    rw [show v x = 1 by unfold v;rw [← e,div_self (Circle.coe_ne_zero _)]]
    exact one_mem_slitPlane
  have h := Complex.imCLM.contDiff.contDiffAt.comp x
    ((Complex.contDiffAt_log b).restrict_scalars ℝ |>.comp (f:=v) x a)
  apply ((contDiffAt_const (c:=f x)).add (h.div_const (2*Real.pi))).congr_of_eventuallyEq
  filter_upwards [projected_log hf x] with y h
  exact h.trans (by rw [e y];rfl)
end Welding
end
end ANNS.ChapterIII.Dynamics
