module

public import ANNS.ChapterIII.ComplexifyTerms

/-! # ANNS III.2.57. A uniform bound for the complexified series, including zero variables -/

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

namespace Complexification

theorem norm_product_le (a : Fin k → Fin n) : ‖product a‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [one_mul,product_apply,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ norm_le_pi_norm (v i) (a i)

theorem norm_term (P : R n [×k]→L[ℝ] ℝ) : ‖term P‖ ≤ n ^ k * ‖P‖ := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _a : Fin k → Fin n, ‖P‖ := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      rw [norm_smul,Complex.norm_real]
      refine (mul_le_of_le_one_right (norm_nonneg _) (norm_product_le _)).trans ?_
      simpa only [norm_basis,Finset.prod_const_one,mul_one] using
        P.le_opNorm (fun i ↦ basis (a i))
    _ = _ := by simp

def series (p : FormalMultilinearSeries ℝ (R n) ℝ) :
    FormalMultilinearSeries ℂ (H n) ℂ := fun i ↦ term (p i)

theorem positive_radius (p : FormalMultilinearSeries ℝ (R n) ℝ) (h : 0 < p.radius) :
    0 < (series p).radius := by
  obtain ⟨C,r,hc,hr,hp⟩ := p.le_mul_pow_of_radius_pos h
  let a : ℝ≥0 := ⟨((n+1 : ℝ)*r)⁻¹, by positivity⟩
  have ha : 0 < (a : ℝ) := by change 0 < ((n+1 : ℝ)*r)⁻¹; positivity
  apply lt_of_lt_of_le (ENNReal.coe_pos.mpr (show 0 < a from ha))
  apply (series p).le_radius_of_bound C
  intro j
  have ht : ‖series p j‖ ≤ (n+1 : ℝ)^j * (C * r^j) :=
    (norm_term (p j)).trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
      (by linarith : (n : ℝ) ≤ n+1) _) (hp j) (norm_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_right ht (pow_nonneg ha.le j)).trans_eq ?_
  have e : ((n+1 : ℝ)*r) * (a : ℝ) = 1 := mul_inv_cancel₀ (by positivity)
  calc
    _ = C * (((n+1 : ℝ)*r) * (a : ℝ)) ^ j := by simp only [mul_pow]; ring
    _ = C := by rw [e,one_pow,mul_one]

end Complexification

end ANNS.ChapterIII.Gradient
