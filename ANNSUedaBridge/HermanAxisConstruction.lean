module

public import ANNSUedaBridge.HermanAxisBounded

/-! # ANNS III.3.11. The inverse step with a universal loss, constructed from the input lift. -/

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
namespace Herman
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
theorem quotient_construction : QuotientConstruction := by
  intro A d r F J V a s b f
  obtain ⟨W,w⟩ := a.axis_bounded s b f
  exact ⟨W,quotientLift A d F J,physicalAngle A d J,w,a.orbit_chart,
    fun h => ⟨_,a.lift_mark h⟩⟩

theorem universal_inverse_step : ∃ D : ℝ, 1 ≤ D ∧ InverseStep D :=
  quotient_construction.inverse
end Herman
end
end ANNS.ChapterIII.Dynamics
