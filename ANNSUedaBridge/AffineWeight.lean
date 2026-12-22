module

public import ANNSUedaBridge.AffineLevi

/-! # ANNS V.4.10. A common lower bound on the Levi form and estimates of the weight Φ⁻³. -/

@[expose] public section
open Set Filter Function
open scoped Topology ContDiff Classical ComplexConjugate
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent
open TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexGeometry.Atlas ANNS.ChapterIII.FlatPrimitive
open scoped Manifold
namespace ANNS.ChapterV.Affine
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1950000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 6100
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Atlas X} {B : Atlas Y} {J : Type} {n : ℕ}

open Wirtinger Levi UedaLevi
namespace Calculus
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {z v : E} {q : E → ℂ} {s t : E → ℝ} {a ε : ℝ}


def weight (s : E → ℝ) := power s (-(3/2))

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem weight_eq (h : 0 < s z) : weight s z = (root s z ^ 3)⁻¹ := by
  rw [weight,power,Real.rpow_neg h.le,root,Real.sqrt_eq_rpow,← Real.rpow_mul_natCast h.le]
  norm_num

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem weight_pos (h : 0 < s z) : 0 < weight s z := Real.rpow_pos_of_pos h _

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem weight_le (h : 1 ≤ s z) : weight s z ≤ 1 := by
  rw [weight_eq (one_pos.trans_le h)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.mpr h))

theorem lower (h : Pluriharmonic.At q z) (v : E) :
    weight (sq 1 q) z * (energy q z v / 2) ≤ value (root (sq 1 q)) z v := by
  have hp := one_pos.trans_le (sq_pos q z)
  have ht : 0 < root (sq 1 q) z := Real.sqrt_pos.mpr hp
  rw [weight_eq hp,inv_mul_le_iff₀ (pow_pos ht _)]
  linarith [formula_380 h v,sq_nonneg ‖cross q z v‖]

theorem weight_lower (h : Pluriharmonic.At q z) (v : E) :
    -(3/2) * weight (sq 1 q) z * energy q z v ≤ value (weight (sq 1 q)) z v := by
  have hp := one_pos.trans_le (sq_pos q z)
  have hw := weight_pos hp
  rw [weight,power_value (sq_smooth h.1 _) hp,sq_value h]
  let w := weight (sq 1 q) z
  have hd : w / sq 1 q z ≤ w := div_le_self hw.le (sq_pos q z)
  have h₁ := mul_le_mul_of_nonneg_right hd (energy_pos q z v)
  have h₂ := mul_nonneg (div_nonneg hw.le hp.le)
    (div_nonneg (sq_nonneg ‖formD (sq 1 q) z v‖) hp.le)
  unfold w weight at *
  linarith

theorem formD_size (h : Pluriharmonic.At q z) (v : E) :
    ‖formD (sq 1 q) z v‖ ≤ sq 1 q z * (‖D q z v‖ + ‖D (co q) z v‖) := by
  have hm : ‖q z‖ ≤ sq 1 q z := by
    unfold sq modulus
    nlinarith [sq_nonneg (‖q z‖ - 1)]
  rw [d_sq (h.1.differentiableAt (by norm_num))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,mul_comm ‖D q z v‖,← mul_add]
  exact mul_le_mul_of_nonneg_right hm (by positivity)

theorem weight_size (h : Pluriharmonic.At q z) (v : E) :
    ‖formD (weight (sq 1 q)) z v‖ ≤
      (3/2) * weight (sq 1 q) z * (‖D q z v‖ + ‖D (co q) z v‖) := by
  have hp := one_pos.trans_le (sq_pos q z)
  have hw := weight_pos hp
  rw [weight,power_derivative ((sq_smooth h.1 _).differentiableAt (by norm_num)) hp,
    abs_neg,abs_of_pos (by norm_num : (0:ℝ) < 3/2)]
  apply le_trans (mul_le_mul_of_nonneg_left (formD_size h v)
    (mul_nonneg (by norm_num) (div_nonneg hw.le hp.le)))
  apply le_of_eq
  field_simp
  exact mul_comm _ _

end Calculus

end
end ANNS.ChapterV.Affine
