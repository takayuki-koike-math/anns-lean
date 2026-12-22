module

public import ANNSUedaBridge.HermanScaleTransport

/-! # ANNS III.3.11. Quantitative estimates for the periodic exponential coordinate. -/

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
theorem periodExp_add (A : ℝ) (z w : ℂ) :
    periodExp A (z+w) = periodExp A z * periodExp A w := by
  rw [periodExp,periodExp,periodExp,turn_formula,turn_formula,turn_formula,
    add_div,mul_add,Complex.exp_add]

theorem periodExp_neg (A : ℝ) (z : ℂ) : periodExp A (-z) = (periodExp A z)⁻¹ := by
  rw [periodExp,periodExp,turn_formula,turn_formula,neg_div,mul_neg,Complex.exp_neg]

theorem periodExp_mark (A d : ℝ) : periodExp A (d*I) = markRadius A d := by
  rw [periodExp,turn_formula,markRadius,ofReal_exp]
  congr 1
  push_cast
  rw [← mul_div_assoc,show (2*(Real.pi:ℂ)*I)*(d*I) = -2*(Real.pi:ℂ)*d by
    rw [mul_mul_mul_comm,Complex.I_mul_I];ring]

theorem periodExp_norm_arg (p : 0 < A) (z : ℂ) :
    ‖(2*(Real.pi:ℂ)*I)*(z/A)‖ = 2*Real.pi*‖z‖/A := by
  simp only [norm_mul,norm_div,norm_real,norm_I,Complex.norm_ofNat,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,abs_of_pos p,mul_one]
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
