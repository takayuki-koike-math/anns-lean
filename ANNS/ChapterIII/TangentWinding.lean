module

public import ANNS.ChapterI.CircleWinding

/-! # ANNS v1.2 p.517, III.2.178. The actual direction of a complex tangent coordinate -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3200
set_option maxHeartbeats 720000

open Set Filter unitInterval ANNS.AlgebraicTopology
open scoped Topology Classical Real ComplexConjugate
namespace ANNS.ChapterIII.ComplexGeometry.TangentIndex


/-- Angular component. It will only be used on circles with no zeros. -/
def direction (z : ℂ) : Circle := Circle.exp z.arg

theorem coe_direction {z : ℂ} (hz : z ≠ 0) :
    (direction z : ℂ) = z / (‖z‖ : ℂ) := by
  rw [eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)),mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem direction_mul {z w : ℂ} (hz : z ≠ 0) (hw : w ≠ 0) :
    direction (z*w) = direction z * direction w := by
  apply Subtype.ext
  change (direction (z*w) : ℂ) = (direction z : ℂ) * (direction w : ℂ)
  rw [coe_direction (mul_ne_zero hz hw),coe_direction hz,coe_direction hw,
    norm_mul,Complex.ofReal_mul,div_mul_div_comm]

theorem direction_pow {z : ℂ} (hz : z ≠ 0) (m : ℕ) :
    direction (z^m) = direction z ^ m := by
  induction m with
  | zero => simp [direction]
  | succ m ih => rw [pow_succ,pow_succ,direction_mul (pow_ne_zero m hz) hz,ih]

theorem direction_conj {z : ℂ} (hz : z ≠ 0) : direction (conj z) = (direction z)⁻¹ := by
  apply Subtype.ext
  rw [Circle.coe_inv_eq_conj,coe_direction hz,coe_direction (show conj z ≠ 0 by simpa using hz),map_div₀,Complex.conj_ofReal,Complex.norm_conj]

theorem direction_scale {r : ℝ} (hr : 0 < r) (z : ℂ) :
    direction (r*z) = direction z := by
  rw [direction,direction,Complex.arg_ofReal_mul hr]

theorem direction_unit (z : Circle) : direction z = z := Circle.exp_arg z

end ANNS.ChapterIII.ComplexGeometry.TangentIndex
