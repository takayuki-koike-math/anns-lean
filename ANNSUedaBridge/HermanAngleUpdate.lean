module

public import ANNSUedaBridge.HermanAngleStep

/-! # ANNS III.3.11. The angular lift realizes the chosen step exactly. -/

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
theorem PeriodData.angle_update (a : PeriodData A d r F J) (i : z ∈ branchRegion A d)
    (h : z ∈ band 3) :
    quotientLift A d F J (discAngle A d z) = discAngle A d (advanceAt A d F J z) := by
  have s := a.angle_central h
  have u : z ∈ band 4 := band_mono (by norm_num) h
  have e := a.step_size i
  have t : advanceAt A d F J z ∈ band 4 := (small_step h e).1
  apply angular_unique
  · rw [a.lift_image s i (a.angle_turn u) (a.weight_ne u),a.angle_turn t]
  have m := a.angle_step h (w:=advanceAt A d F J z) e
  rw [norm_sub_rev] at m
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans_lt
    ((add_le_add (a.lift_near s) m).trans_lt (by norm_num))
end Herman
end
end ANNS.ChapterIII.Dynamics
