module

public import ANNSUedaBridge.WeldingLiftMatch

/-! # ANNS III.3.11. The analytic circle map and its nonanalytic smooth conjugacy from one disk. -/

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

/-- Rotation number and regularity of both directions, in the chosen
positive lift and as traces on the actual circle. -/
structure SmoothCounterexample (θ : ℝ) (g h : Circle ≃ₜ Circle)
    (o : PreservesUnitOrientation g) (b : PreservesUnitOrientation h) : Prop where
  angle : unitRotationNumber o = θ
  realAnalytic : RealAnalytic g o
  regular : RegularCircle h b
  smooth : SmoothTrace h
  inverse : SmoothTrace h.symm
  equation : ∀ z, g (h z) = h (point θ * z)
  nonanalytic : ¬ HolomorphicTrace h
  nonanalytic_inv : ¬ HolomorphicTrace h.symm
  noTrace : ¬ HasTrace g

theorem SmoothOnly.example_data (a : SmoothOnly (rot θ) u v k l) :
    SmoothCounterexample θ a.action.homeo a.coordinate.homeo
      a.action.orientation a.coordinate.orientation :=
  ⟨a.angle,a.action.realAnalytic a.analytic a.invAnalytic,a.coordinate.regular,
    a.smooth_coordinate.1,a.smooth_coordinate.2,a.rotates,
    fun h => a.not_analytic ((analytic_iff a.coordinate.maps).mpr h),
    fun h => a.no_inverse ((analytic_iff a.coordinate.back).mpr h),a.no_trace⟩
end Welding
end
end ANNS.ChapterIII.Dynamics
