module

public import ANNSUedaBridge.WeldingLiftSmooth

/-! # ANNS III.3.11. The rotation number of the smooth circle example. -/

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

theorem SmoothOnly.rotates (a : SmoothOnly (rot θ) u v k l) (z : Circle) :
    a.action.homeo (a.coordinate.homeo z) =
      a.coordinate.homeo (point θ * z) := by
  have e : point θ = onCircle (rot θ) a.unit :=
    Subtype.ext (turn_circle θ).symm
  rw [e]
  exact a.equation z

theorem SmoothOnly.angle (a : SmoothOnly (rot θ) u v k l) :
    unitRotationNumber a.action.orientation = θ := by
  obtain ⟨R,p,n,_,c⟩ := remark_3_11_rigid θ
  refine (lemma_3_2_unit_conjugacy p a.action.orientation a.coordinate.orientation ?_).trans n
  intro z
  have e : R z = point θ*z := c z
  rw [e,a.rotates]
end Welding
end
end ANNS.ChapterIII.Dynamics
