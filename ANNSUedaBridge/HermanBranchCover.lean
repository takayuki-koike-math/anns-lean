module

public import ANNSUedaBridge.HermanBranchAnalytic

/-! # ANNS III.3.11. Reduction to the principal period for a nonzero point. -/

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
theorem periodExp_period (p : 0 < A) (z : ℂ) (n : ℤ) :
    periodExp A (z+n*A) = periodExp A z := by
  rw [periodExp,add_div,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr p.ne'),turn_int]
  rfl

theorem periodExp_exists (p : 0 < A) (u : w ≠ 0) :
    ∃ z : ℂ, 0 ≤ z.re ∧ z.re < A ∧ periodExp A z = w := by
  let x := Complex.log w / (2*(Real.pi:ℂ)*I)
  have t : CircleKAM.turn x = w := by
    rw [turn_formula]
    unfold x
    rw [mul_div_cancel₀ _ (mul_ne_zero
      (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero),Complex.exp_log u]
  let n : ℤ := -⌊x.re⌋
  refine ⟨x*A+n*A,?_,?_,?_⟩
  · have v : 0 ≤ (x.re+n)*A := mul_nonneg (by
      simp only [n,Int.cast_neg,← sub_eq_add_neg]
      exact Int.fract_nonneg x.re) p.le
    simpa [add_mul] using v
  · have v : (x.re+n)*A < A := mul_lt_of_lt_one_left p (by
      simp only [n,Int.cast_neg,← sub_eq_add_neg]
      exact Int.fract_lt_one x.re)
    simpa [add_mul] using v
  rw [periodExp_period p,periodExp,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr p.ne'),t]
end Herman
end
end ANNS.ChapterIII.Dynamics
