module

public import ANNSUedaBridge.HermanAxisEndpoints

/-! # ANNS III.3.11. An increasing fundamental parameter for unit translation. -/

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
theorem Spacious.interval_disc (a : Spacious A d r) (t : ℝ) :
    AnalyticAt ℝ (axisInterval A (discAngle A d)) t ∧
    0 < deriv (axisInterval A (discAngle A d)) t :=
  a.interval_smooth (a.angle_axis _) (a.angle_positive _)

theorem Spacious.axis_disc (a : Spacious A d r) :
    Fundamental (rigid 1) (axisInterval A (discAngle A d)) := by
  refine ⟨fun t _ => (a.interval_disc t).1,fun t _ => (a.interval_disc t).2,?_⟩
  filter_upwards with t
  rw [axisInterval,axisInterval,add_mul,one_mul,ofReal_add,angle_period a.pos,add_re,
    one_re,rigid_apply,add_comm]
end Herman
end
end ANNS.ChapterIII.Dynamics
