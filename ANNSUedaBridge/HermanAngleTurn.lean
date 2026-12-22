module

public import ANNSUedaBridge.HermanAngleVariation

/-! # ANNS III.3.11. The angular formula lifts the required disc automorphism. -/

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
theorem band_neg (i : z ∈ band r) : -z ∈ band r := by simpa [band] using i

theorem angular_neg (z : ℂ) : CircleKAM.turn (-z) = (CircleKAM.turn z)⁻¹ := by
  rw [turn_formula,turn_formula,mul_neg,Complex.exp_neg]

theorem Spacious.angle_turn (a : Spacious A d r) (i : z ∈ band 4) :
    CircleKAM.turn (discAngle A d z) = discShift (markRadius A d) (periodExp A z) := by
  rw [discAngle,sub_eq_add_neg,angular_add,angular_add,angular_neg,correctionAngle,
    correctionAngle,turn_log (a.weight_ne (band_neg i)),turn_log (a.weight_ne i),
    discWeight,discWeight,periodExp_neg,discShift,← div_eq_mul_inv]
  change periodExp A z * (1-(markRadius A d:ℂ)*(periodExp A z)⁻¹) / _ = _
  rw [mul_sub,mul_one,mul_left_comm, mul_inv_cancel₀ (periodExp_ne _ _),mul_one]

theorem weight_neg_mul (A d : ℝ) (z : ℂ) :
    discWeight A d (-z) * discWeight A d z = (markRadius A d:ℂ)^2 := by
  rw [discWeight,discWeight,periodExp_neg,mul_mul_mul_comm,inv_mul_cancel₀ (periodExp_ne _ _),
    mul_one,pow_two]
end Herman
end
end ANNS.ChapterIII.Dynamics
