module

public import ANNS.ChapterIII.PerezOuter

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory Function
open scoped Topology Real ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez.Area

/-- Cancel the first Laurent term on the outer circle. -/
theorem cancel {z : ℂ} {R : ℝ} (h : 1 < ‖z‖) (hR : ‖z‖ ≤ R) :
    ‖z⁻¹ - conj z / (R:ℂ)^2‖ = 1/‖z‖ - ‖z‖/R^2 := by
  have rp := zero_lt_one.trans h
  have Rp := lt_of_lt_of_le rp hR
  have e : z⁻¹ - conj z / (R:ℂ)^2 =
      conj z * ((↑((‖z‖ ^ 2)⁻¹ - (R^2)⁻¹ : ℝ)) : ℂ) := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.ofReal_sub,
      Complex.ofReal_inv (R ^ 2), Complex.ofReal_pow, mul_sub, div_eq_mul_inv]
  have aux : 0 ≤ (‖z‖ ^ 2)⁻¹ - (R^2)⁻¹ := by
    apply sub_nonneg.mpr
    gcongr
  rw [e, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg aux]
  field_simp

theorem shear_bound {b z v d : ℂ} {R D M : ℝ}
    (hr : 1 < ‖z‖) (hR : ‖z‖ ≤ R) (hD : 0 ≤ D)
    (hl : 2*‖b‖ + 2*D ≤ R)
    (hv : v = b*z⁻¹ + d*z⁻¹^2) (hd : ‖d‖ ≤ D) (hm : ‖v‖ ≤ M) :
    ‖shear (b / (R:ℂ)^2) (z + v)‖ ≤ R + (D + ‖b‖*M)/R^2 := by
  have Rp := (zero_lt_one.trans hr).trans_le hR
  have e : shear (b / (R:ℂ)^2) (z + v) =
      z + b * (z⁻¹ - conj z / (R:ℂ)^2) + d*z⁻¹^2 - b / (R:ℂ)^2 * conj v := by
    rw [shear_apply, map_add, hv]
    ring
  rw [e]
  refine le_trans (norm_sub_le _ _) ?_
  refine le_trans (add_le_add (norm_add_le _ _) le_rfl) ?_
  refine le_trans (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) ?_
  rw [norm_mul, cancel hr hR, norm_mul, norm_pow, norm_inv,
    norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Rp,
    Complex.norm_conj, inv_pow, ← div_eq_mul_inv]
  refine le_trans ?_ (outer_bound hr.le hR (norm_nonneg b) hD hl (M := M))
  gcongr

end ANNS.ChapterIII.Dynamics.Perez.Area
