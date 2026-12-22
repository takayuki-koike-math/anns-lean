module

public import ANNSUedaBridge.HermanScaleProduct

/-! # ANNS III.3.11. Lower bounds for the disc automorphism denominator. -/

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
theorem Spacious.mark_weight (a : Spacious A d r) :
    d * markRadius A d ≤ A * (1 - markRadius A d) := by
  have h : d/A + 1 ≤ Real.exp (2*Real.pi*d/A) := by
    apply le_trans _ (Real.add_one_le_exp _)
    exact add_le_add_left (div_le_div_of_nonneg_right
      (by nlinarith [Real.pi_gt_three,a.height]) a.pos.le) _
  have e : Real.exp (2*Real.pi*d/A) * markRadius A d = 1 := by
    rw [markRadius,← Real.exp_add,show 2*Real.pi*d/A + -2*Real.pi*d/A = 0 by ring,
      Real.exp_zero]
  have u := mul_le_mul_of_nonneg_right h (mark_pos A d).le
  rw [e,add_mul,one_mul,div_mul_eq_mul_div] at u
  have t := (div_le_iff₀ a.pos).mp (le_sub_iff_add_le.mpr u)
  linarith

theorem Spacious.denominator (a : Spacious A d r) :
    min A d ≤ 2 * A * (1-markRadius A d ^ 2) := by
  have t := a.mark_weight
  have b := mul_le_mul_of_nonneg_right (min_le_right A d) (mark_pos A d).le
  have u := mul_le_mul_of_nonneg_right (min_le_left A d) (sub_nonneg.mpr a.mark_lt.le)
  have p := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right (mark_pos A d).le a.mark_lt.le) a.pos.le
  linarith only [t,b,u,p]
end Herman
end
end ANNS.ChapterIII.Dynamics
