module

public import ANNSUedaBridge.HermanScaleParameters

/-! # ANNS III.3.11. Bounds for products of the radii, retaining a fixed exponential margin. -/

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
theorem Spacious.product (a : Spacious A d r) :
    100000000 * (markRadius A d * bandRadius r * expMargin A) ≤ min A d := by
  apply le_trans _ a.gap
  rw [markRadius,bandRadius,expMargin,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp]
  have v : 7/A ≤ 7 := div_le_self (by norm_num) a.long.le
  rw [mul_div_assoc,mul_div_assoc]
  linarith only [mul_le_mul_of_nonneg_left v Real.pi_pos.le,Real.pi_pos]

theorem Spacious.plain (a : Spacious A d r) :
    100000000 * (markRadius A d * bandRadius r) ≤ min A d := by
  have m := mark_pos A d
  have n := bandRadius_pos r
  exact (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (mul_nonneg m.le n.le)
    (margin_one a.pos)) (by norm_num : (0:ℝ) ≤ 100000000)).trans a.product

theorem Spacious.min_pos (a : Spacious A d r) : 0 < min A d := lt_min a.pos a.height
end Herman
end
end ANNS.ChapterIII.Dynamics
