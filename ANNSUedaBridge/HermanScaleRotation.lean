module

public import ANNSUedaBridge.HermanScaleValid

/-! # ANNS III.3.11. Distance of a one-step angular multiplier from its unperturbed value. -/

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
theorem periodExp_real (A x : ℝ) : ‖periodExp A x‖ = 1 := by
  rw [periodExp,turn_modulus,← ofReal_div,ofReal_im,mul_zero,Real.exp_zero]

theorem periodExp_one (A : ℝ) : ‖periodExp A 1‖ = 1 := by
  simpa only [ofReal_one] using periodExp_real A 1

theorem periodExp_one_le (p : 0 < A) : A * ‖periodExp A 1-1‖ ≤ 16 := by
  rcases le_or_gt A 8 with l|l
  · have t := norm_sub_le (periodExp A 1) 1
    rw [periodExp_one,norm_one] at t
    nlinarith
  rw [periodExp,turn_formula]
  have i : ‖(2*(Real.pi:ℂ)*I)*((1:ℂ)/A)‖ ≤ 1 := by
    rw [periodExp_norm_arg p,norm_one,div_le_iff₀ p]
    linarith [Real.pi_lt_four]
  apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le i) p.le).trans
  rw [periodExp_norm_arg p,norm_one,mul_one,← mul_div_assoc,mul_div_cancel₀ _ p.ne']
  linarith [Real.pi_lt_four]
end Herman
end
end ANNS.ChapterIII.Dynamics
