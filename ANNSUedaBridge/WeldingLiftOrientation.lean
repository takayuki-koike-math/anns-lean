module

public import ANNSUedaBridge.WeldingLiftPositive

/-! # ANNS III.3.11. Orientation on the circle in the sense of cyclic order. -/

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
theorem Diffeo.orientation (p : Diffeo k l) : PreservesUnitOrientation p.homeo := by
  obtain ⟨f,h,e⟩ := lift_exists p.homeo
  have t : SmoothTrace p.homeo := p.smoothed.1
  have b := (t.contDiff_lift h e).differentiable (by simp)
  exact increasing_orientation h (strictMono_of_deriv_pos fun x => p.speed e (b x)) e

theorem Diffeo.realAnalytic (p : Diffeo k l) (a : TraceAnalytic k) (b : TraceAnalytic l) :
    Collar.RealAnalytic p.homeo p.orientation := by
  obtain ⟨G,h,u⟩ := (analytic_iff p.maps).mp a
  obtain ⟨H,t,v⟩ := (analytic_iff p.back).mp b
  exact analytic_of_extensions (g:=p.homeo) (G:=G) (H:=H) ⟨h,u⟩ ⟨t,v⟩ p.orientation
end Welding
end
end ANNS.ChapterIII.Dynamics
