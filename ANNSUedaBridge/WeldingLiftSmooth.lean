module

public import ANNSUedaBridge.WeldingLiftOrientation

/-! # ANNS III.3.11. Smooth lifts with smooth inverse in the one-turn convention. -/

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
/-- Real-variable formulation for the chosen degree-one lift. -/
def RegularCircle (g : Circle ≃ₜ Circle) (o : PreservesUnitOrientation g) : Prop :=
  ContDiff ℝ ∞ (unitOrientationLift o : CircleDeg1Lift) ∧
    ContDiff ℝ ∞ (↑(unitOrientationLift o)⁻¹ : CircleDeg1Lift)

theorem regular_of_traces (o : PreservesUnitOrientation g) (s : SmoothTrace g)
    (t : SmoothTrace g.symm) : RegularCircle g o := by
  have c : Continuous (unitOrientationLift o:CircleDeg1Lift) :=
    (CircleDeg1Lift.toOrderIso (unitOrientationLift o)).continuous
  have d : Continuous (↑(unitOrientationLift o)⁻¹:CircleDeg1Lift) :=
    (CircleDeg1Lift.toOrderIso (unitOrientationLift o)⁻¹).continuous
  refine ⟨s.contDiff_lift c (unitOrientationLift_projection o),t.contDiff_lift d ?_⟩
  intro x
  apply g.injective
  rw [g.apply_symm_apply]
  unfold proj
  rw [← unitOrientationLift_projection o,CircleDeg1Lift.units_apply_inv_apply]

theorem Diffeo.regular (p : Diffeo k l) : RegularCircle p.homeo p.orientation :=
  regular_of_traces _ p.smoothed.1 p.smoothed.2
end Welding
end
end ANNS.ChapterIII.Dynamics
