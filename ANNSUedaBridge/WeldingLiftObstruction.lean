module

public import ANNSUedaBridge.WeldingLiftRotation

/-! # ANNS III.3.11. Failure even for analytic surjections from other rotations. -/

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

theorem trace_of_realAnalytic {o : PreservesUnitOrientation g}
    (a : RealAnalytic g o) : HolomorphicTrace g := by
  obtain ⟨G,e⟩ := _root_.ANNS.ChapterIII.Dynamics.Collar.extend
    a.1 (unitOrientationLift_projection o)
  exact ⟨G,e.hol,e.agrees⟩

theorem SmoothOnly.no_rotation (a : SmoothOnly (rot θ) u v k l) :
    ¬ AnalyticRotation a.action.homeo θ := by
  rintro ⟨h,o,b,c⟩
  apply a.no_semiconjugacy h _ (trace_of_realAnalytic b)
  intro z
  have e : point θ = onCircle (rot θ) a.unit :=
    Subtype.ext (turn_circle θ).symm
  rw [← e,c]

theorem SmoothOnly.no_trace (a : SmoothOnly (rot θ) u v k l) :
    ¬ HasTrace a.action.homeo :=
  fun p => a.no_rotation ((analytic_trace_iff
    (a.action.realAnalytic a.analytic a.invAnalytic) a.angle).mp p)

theorem SmoothOnly.non_herman (a : SmoothOnly (rot θ) u v k l) :
    ¬ IsHerman θ :=
  fun h => a.no_rotation (remark_3_11_analytic h
    (a.action.realAnalytic a.analytic a.invAnalytic) a.angle)
end Welding
end
end ANNS.ChapterIII.Dynamics
