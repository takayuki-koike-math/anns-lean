module

public import ANNSUedaBridge.WideImaginary

/-! # ANNS III.3.11. Decay of every non-constant mode with the width of the band. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}

variable {t ν ε : ℝ}

theorem absorb (l : 1 ≤ t) (v : 0 ≤ x)
    (a : Real.exp t * x ≤ 4*y + Real.exp (-t) * x) : Real.exp t * x ≤ 8*y := by
  have u : 2 * Real.exp (-t) ≤ Real.exp t := by
    have j := Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)
    linarith [Real.add_one_le_exp t]
  linarith only [a,mul_le_mul_of_nonneg_right u v]

theorem Wide.rise (a : Wide V F θ r) (h : 1 ≤ r) (l : ℤ) (p : 0 < l) :
    Real.exp (2*Real.pi*l*r) * ‖coeff (motion F θ) l‖ ≤ 8*r := by
  have t := a.growth a.pos le_rfl (-l)
  rw [Int.cast_neg,mul_neg,neg_neg,neg_mul,← a.axis.coefficients,Complex.norm_conj] at t
  have u : 1 ≤ 2*Real.pi*l*r := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by linarith [Real.pi_gt_three]) (by exact_mod_cast
        (show (1:ℤ) ≤ l from p))) h
  exact absorb u (norm_nonneg _) t

theorem Wide.coeff_decay (a : Wide V F θ r) (h : 1 ≤ r) (u : l ≠ 0) :
    Real.exp (2*Real.pi*|(l:ℝ)| * r) * ‖coeff (motion F θ) l‖ ≤ 8*r := by
  rcases u.lt_or_gt with p|p
  · have b := a.rise h (-l) (neg_pos.mpr p)
    rw [Int.cast_neg,← a.axis.coefficients,Complex.norm_conj] at b
    rw [abs_of_neg (by exact_mod_cast p : (l:ℝ) < 0)]
    exact b
  rw [abs_of_pos (by exact_mod_cast p : (0:ℝ) < l)]
  exact a.rise h l p

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
