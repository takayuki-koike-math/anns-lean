module

public import ANNSUedaBridge.HermanScaleDenominator

/-! # ANNS III.3.11. Small products for both the excluded disks and the angular displacement. -/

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
theorem Spacious.norm_shift (a : Spacious A d r) (h : ‖w‖ ≤ bandRadius r) :
    ‖w+(markRadius A d:ℂ)‖ ≤ 2*bandRadius r := by
  apply (norm_add_le _ _).trans
  rw [norm_real,Real.norm_eq_abs,abs_of_pos (mark_pos _ _)]
  linarith [a.mark_lt,bandRadius_one (show 0 ≤ r by linarith [a.wide])]

theorem Spacious.product_small (a : Spacious A d r) (h : ‖w‖ ≤ bandRadius r)
    (p : A*‖z‖ ≤ 100*expMargin A) :
    ‖z * (markRadius A d:ℂ) * (w+markRadius A d)‖ ≤ (1-markRadius A d ^ 2)/1000 := by
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (mark_pos _ _)]
  have i := mul_le_mul_of_nonneg_right p (mark_pos A d).le
  have j := mul_le_mul i (a.norm_shift h) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (by norm_num) (margin_pos _).le) (mark_pos _ _).le)
  apply le_of_mul_le_mul_left _ a.pos
  linarith only [j,a.product,a.denominator,mul_pos a.pos a.mark_square]

theorem Spacious.no_collision (a : Spacious A d r) (h : ‖w‖ ≤ bandRadius r)
    (p : A*‖z‖ ≤ 100*expMargin A) :
    z * (markRadius A d:ℂ) * (w+markRadius A d) ≠ 1 - (markRadius A d:ℂ)^2 := by
  intro e
  have u := a.product_small h p
  rw [e,← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_pos a.mark_square] at u
  linarith [a.mark_square]
end Herman
end
end ANNS.ChapterIII.Dynamics
