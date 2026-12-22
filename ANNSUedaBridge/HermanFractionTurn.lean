module

public import ANNSUedaBridge.HermanFractionLift

/-! # ANNS III.3.11. Compatibility of the lift with the transformed quotient. -/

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
theorem PeriodData.lift_turn (a : PeriodData A d r F J) (i : z ∈ band (r+3)) :
    CircleKAM.turn (quotientLift A d F J z) =
      rotationRatio A d F J (CircleKAM.turn z) * CircleKAM.turn z := by
  have h := slitPlane_ne_zero (log_domain ((a.unitRatio_near i).trans (by norm_num)))
  have b : CircleKAM.turn (↑(A⁻¹:ℝ)) = periodExp A 1 := by rw [periodExp,one_div,ofReal_inv]
  rw [quotientLift,angular_add,turn_log h,angular_add,b,unitRatio,
    mul_assoc,mul_div_cancel₀ _ (periodExp_ne _ _),mul_comm]

theorem PeriodData.lift_image (a : PeriodData A d r F J) (i : w ∈ band (r+3))
    (j : z ∈ branchRegion A d)
    (e : CircleKAM.turn w = discShift (markRadius A d) (periodExp A z))
    (t : 1 - (markRadius A d:ℂ)*periodExp A z ≠ 0) :
    CircleKAM.turn (quotientLift A d F J w) =
      discShift (markRadius A d) (periodExp A (advanceAt A d F J z)) := by
  rw [a.lift_turn i,a.ratio_step j (turn_annulus i) e t]
end Herman
end
end ANNS.ChapterIII.Dynamics
