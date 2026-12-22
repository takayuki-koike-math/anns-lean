module

public import ANNSUedaBridge.WeldingLiftRegular

/-! # ANNS III.3.11. The lifted derivative equals the angular speed of the trace. -/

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
def projectedPath (t : ℝ) := (proj t:ℂ)
def tangentFactor := ((2*Real.pi:ℝ):ℂ)*I

theorem tangent_nonzero : tangentFactor ≠ 0 :=
  mul_ne_zero (ofReal_ne_zero.mpr (by positivity)) I_ne_zero

theorem projected_deriv (a : DifferentiableAt ℝ f x) :
    HasDerivAt (projectedPath ∘ f)
      (projectedPath (f x) * (tangentFactor * ((deriv f x:ℝ):ℂ))) x := by
  have p := ((a.hasDerivAt.const_mul (2*Real.pi)).ofReal_comp.mul_const I).cexp
  simp only [projectedPath,proj,Circle.coe_exp,Function.comp_def,tangentFactor]
  convert p using 1
  push_cast
  ring

theorem projected_id (x : ℝ) :
    HasDerivAt projectedPath (projectedPath x*tangentFactor) x := by
  simpa only [id_eq,comp_id,deriv_id,ofReal_one,mul_one] using
    projected_deriv (differentiableAt_id (𝕜:=ℝ) (x:=x))

theorem projected_mem (x : ℝ) : projectedPath x ∈ rim := unit_circle (proj x)
end Welding
end
end ANNS.ChapterIII.Dynamics
