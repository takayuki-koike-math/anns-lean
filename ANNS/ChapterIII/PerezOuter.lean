module

public import ANNS.ChapterIII.PerezShear

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Set Filter Metric MeasureTheory Function
open scoped Topology Real ComplexConjugate

namespace ANNS.ChapterIII.Dynamics.Perez.Area

/-- A quadratic outer approximation. The term of order 1/r is removed by
the shear, keeping a uniform error of order 1/R² for the entire annulus. -/
theorem outer_bound {r R b D M : ℝ} (hr : 1 ≤ r) (hR : r ≤ R)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hl : 2*b + 2*D ≤ R) :
    r + b*(1/r - r/R^2) + D/r^2 + b/R^2*M ≤ R + (D+b*M)/R^2 := by
  have rp : 0 < r := by linarith
  have Rp : 0 < R := by linarith
  have v : 0 ≤ R-r := sub_nonneg.mpr hR
  have a : 1/r - r/R^2 ≤ 2*(R-r)/R := by
    field_simp
    nlinarith [mul_nonneg (mul_nonneg Rp.le v) (sub_nonneg.mpr hr),sq_nonneg (R-r)]
  have c : 1/r^2 - 1/R^2 ≤ 2*(R-r)/R := by
    field_simp
    nlinarith [mul_nonneg (mul_nonneg Rp.le v)
      (show 0 ≤ r^2 - 1 by nlinarith),sq_nonneg (R-r)]
  have d : (2*b+2*D)*(R-r)/R ≤ R-r := by
    rw [div_le_iff₀ Rp, mul_comm (R-r)]
    exact mul_le_mul_of_nonneg_right hl v
  have h₁ := mul_le_mul_of_nonneg_left a hb
  have h₂ := mul_le_mul_of_nonneg_left c hD
  simp only [div_eq_mul_inv] at h₁ h₂ d ⊢
  linarith only [h₁,h₂,d]

end ANNS.ChapterIII.Dynamics.Perez.Area
