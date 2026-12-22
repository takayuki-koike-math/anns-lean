module

public import ANNSUedaBridge.HermanScaleCover

/-! # ANNS III.3.11. A uniform estimate within seven units of a marked point. -/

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
theorem exp_error (z : ℂ) : ‖Complex.exp z - 1‖ ≤ ‖z‖*Real.exp ‖z‖ := by
  simpa using Complex.norm_exp_sub_sum_le_norm_mul_exp z 1

theorem periodExp_small (p : 0 < A) (h : ‖z‖ ≤ 7) :
    A * ‖periodExp A z - 1‖ ≤ 100 * expMargin A := by
  rw [periodExp,turn_formula]
  apply (mul_le_mul_of_nonneg_left (exp_error _) p.le).trans
  rw [periodExp_norm_arg p,← mul_assoc,mul_div_cancel₀ _ p.ne']
  have u : 2*Real.pi*‖z‖ ≤ 2*Real.pi*7 :=
    mul_le_mul_of_nonneg_left h (by positivity)
  exact mul_le_mul (u.trans (by linarith [Real.pi_lt_four]))
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right u p.le)) (Real.exp_pos _).le
    (by norm_num)

theorem periodExp_centered (A d : ℝ) (z : ℂ) :
    periodExp A z - markRadius A d =
      (periodExp A (z-d*I)-1) * (markRadius A d:ℂ) := by
  rw [sub_mul,one_mul,← periodExp_mark,← periodExp_add,sub_add_cancel]

theorem Spacious.avoids (h : Spacious A d r) (p : ‖w‖ ≤ bandRadius r)
    (i : ‖z-d*I‖ ≤ 7) :
    (periodExp A z - markRadius A d) * (w+markRadius A d) ≠ 1 - (markRadius A d:ℂ)^2 := by
  rw [periodExp_centered]
  exact h.no_collision p (periodExp_small h.pos i)
end Herman
end
end ANNS.ChapterIII.Dynamics
