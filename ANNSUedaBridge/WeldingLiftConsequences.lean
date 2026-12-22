module

public import ANNSUedaBridge.WeldingLiftExample

/-! # ANNS III.3.11. The smooth conjugacy and its inverse fail actual analytic linearization. -/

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
variable {o : PreservesUnitOrientation g} {b : PreservesUnitOrientation h}

theorem SmoothCounterexample.not_realAnalytic (a : SmoothCounterexample θ g h o b) :
    ¬ RealAnalytic h b := fun u => a.nonanalytic (trace_of_realAnalytic u)

theorem SmoothCounterexample.no_rotation (a : SmoothCounterexample θ g h o b) :
    ¬ AnalyticRotation g θ :=
  fun p => a.noTrace ((analytic_trace_iff a.realAnalytic a.angle).mpr p)

theorem SmoothCounterexample.no_surjection (a : SmoothCounterexample θ g h o b)
    (μ : Circle) (H : Circle → Circle) (s : Surjective H) (e : ∀ z, g (H z) = H (μ*z)) :
    ¬ HolomorphicTrace H :=
  fun j => a.noTrace ⟨μ,H,s,e,j⟩
end Welding
end
end ANNS.ChapterIII.Dynamics
