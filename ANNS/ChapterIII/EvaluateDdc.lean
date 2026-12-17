module

public import ANNS.ChapterIII.EvaluateDc
public import ANNS.ChapterIII.DcBracket

/-! # ANNS III.1.16. The exterior-algebra form d dᶜ agrees with the exterior derivative -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

variable {n p q : ℕ}

open Cartesian Levi OneOne NormalCoordinates Matrix Jet
variable {Ω : Opens (H n)} {x : H n}

theorem ddc_two {f : H n → ℂ} (hf : ContDiffAt ℝ 2 f x) (u v : H n) :
    (2 * (Real.pi:ℂ)) * ddc f x u v =
      I * (levi f x u v - levi f x v u) := by
  have h := ddc_second hf u v
  rw [real_smul,ofReal_mul,ofReal_ofNat] at h
  change 4 * (Real.pi:ℂ) * ddc f x u v = second f x v (I • u) - second f x u (I • v) at h
  rw [levi_formula hf,levi_formula hf,second_symm hf v u,second_symm hf (I • v) (I • u),
    second_symm hf (I • u) v,second_symm hf (I • v) u]
  linear_combination h / 2 + (second f x v (I • u) - second f x u (I • v)) / 2 * I_sq

theorem realize11_scale (a : Alg n) (c : ℂ) :
    realize11 (c • a) = c • realize11 a := by
  simp [realize11,Finset.smul_sum,smul_smul]

theorem ddc_extDeriv (f : Scalar Ω) (hx : x ∈ Ω) (u v : H n) :
    realize11 (evaluate Ω x (d (direction Ω) (dc (direction Ω) (f ⊗ₜ[ℂ] 1)))) ![u,v] =
      extDeriv (asOne ∘ dcLinear f.val) x ![u,v] := by
  have hf := (scalar_smooth f hx).of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  rw [ddc_evaluate f hx,realize11_scale,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    realize11_ppForm (hessian f.val) x,form_value]
  change (2 * (Real.pi:ℂ))⁻¹ * (I * (h _ u v - h _ v u)) = ddc f.val x u v
  rw [← levi_matrix hf,← levi_matrix hf,← ddc_two hf,inv_mul_cancel_left₀
    (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))]

end ANNS.ChapterIII.Bidegree
