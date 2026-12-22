module

public import ANNSUedaBridge.HermanScaleRotation

/-! # ANNS III.3.11. Uniform scaled estimate of the variation of the multiplier. -/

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
theorem periodExp_close (p : 1 < A) (h : ‖z-1‖ ≤ 1/10000) :
    A * ‖periodExp A z - periodExp A 1‖ ≤ 1/500 := by
  have v := zero_lt_one.trans p
  have t : ‖periodExp A z - periodExp A 1‖ = ‖periodExp A (z-1) - 1‖ := by
    have j := periodExp_add A (z-1) 1
    rw [sub_add_cancel] at j
    rw [j,← sub_one_mul,norm_mul,periodExp_one,mul_one]
  rw [t,periodExp,turn_formula]
  have o : 2*Real.pi*‖z-1‖ ≤ 1/1000 := by
    linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le,Real.pi_lt_four]
  have i : ‖(2*(Real.pi:ℂ)*I)*((z-1)/A)‖ ≤ 1 := by
    rw [periodExp_norm_arg v,div_le_iff₀ v]
    linarith
  apply (mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_le i) v.le).trans
  rw [periodExp_norm_arg v,← mul_div_assoc,mul_div_cancel₀ _ v.ne']
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
