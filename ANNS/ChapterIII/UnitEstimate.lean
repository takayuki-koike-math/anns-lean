module

public import ANNS.ChapterIII.MonomialMinimum

/-! # ANNS III.2.57. The unit contributes a uniformly small error in scaled directions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

namespace ANNS.ChapterIII.Gradient

open ComplexTangent Filter Set
open scoped Topology NNReal Classical

variable {n m k : ℕ}

namespace Monomial

variable (p : Fin n → ℕ) (z : H n) (j : Fin n)

variable {u F : H n → ℂ}

theorem dominant {a b : ℂ} {d : ℕ} (h : 2 * ‖a‖ ≤ ‖b‖) (hd : 0 < d) :
    ‖b‖ ≤ 2 * ‖a + b * d‖ := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have h₁ : ‖b‖ ≤ ‖b * d‖ := by
    rw [norm_mul,Complex.norm_natCast]
    exact le_mul_of_one_le_right (norm_nonneg _) hd'
  have h₂ : ‖b * d‖ ≤ ‖a + b * d‖ + ‖a‖ := by
    simpa using norm_sub_le (a + b * d) a
  linarith

theorem slope_bound (hu : DifferentiableAt ℂ u z) (hf : DifferentiableAt ℂ F z)
    (h : ∀ᶠ x in 𝓝 z, F x = u x * value p x)
    (hsmall : 2 * ‖fderiv ℂ u z‖ * ‖z‖ ≤ ‖u z‖) (hj : 0 < p j) :
    ‖F z‖ ≤ 2 * ‖fderiv ℂ F z‖ * ‖z j‖ := by
  have ha : 2 * ‖fderiv ℂ u z (step z j)‖ ≤ ‖u z‖ := by
    apply le_trans _ hsmall
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact ((fderiv ℂ u z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((norm_step z j).trans (norm_le_pi_norm z j)) (norm_nonneg _))
  have hb := dominant ha hj
  calc
    ‖F z‖ = ‖u z‖ * ‖value p z‖ := by rw [h.self_of_nhds,norm_mul]
    _ ≤ 2 * ‖fderiv ℂ F z (step z j)‖ := by
      rw [direction p z j hu hf h,norm_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
    _ ≤ 2 * ‖fderiv ℂ F z‖ * ‖z j‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (((fderiv ℂ F z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_step z j) (norm_nonneg _))) zero_le_two

end Monomial

end ANNS.ChapterIII.Gradient
