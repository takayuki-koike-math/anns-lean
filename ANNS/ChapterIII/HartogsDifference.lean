module

public import ANNS.ChapterIII.HartogsCoefficient

/-! # Appendix pp.897–898. The error bound for Mini-Exercise III.1.21 -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace ANNS.ChapterIII.Hartogs

open Filter Set Metric
open scoped Topology NNReal Classical
variable {f : ℂ → ℂ} {R r M : ℝ} {z : ℂ}

def difference (f : ℂ → ℂ) (n : ℕ) (w : ℂ) :=
  (f w - ∑ k ∈ Finset.range n, coeff f k * w^k) / w^n

def error (M R : ℝ) (n : ℕ) (w : ℂ) :=
  M / R^n * (‖w‖ / R) * (1 - ‖w‖ / R)⁻¹

theorem error_tendsto (M R : ℝ) (n : ℕ) :
    Tendsto (error M R n) (𝓝 0) (𝓝 0) := by
  have h : ContinuousAt (error M R n) 0 := by
    unfold error
    fun_prop (disch := simp)
  simpa [error] using h.tendsto

theorem difference_error_sum (n : ℕ) (hf : DifferentiableOn ℂ f (ball 0 R))
    (hz : ‖z‖ < R) (h0 : z ≠ 0) :
    HasSum (fun k ↦ coeff f (k+(n+1)) * z^(k+(n+1)) / z^n)
      (difference f n z - coeff f n) := by
  have h := ((hasSum_nat_add_iff' (n+1)).mpr (coeff_hasSum hf hz)).div_const (z^n)
  rw [Finset.sum_range_succ,← sub_sub,sub_div,mul_div_cancel_right₀ _ (pow_ne_zero n h0)] at h
  exact h

theorem difference_error (n : ℕ) (hf : DifferentiableOn ℂ f (ball 0 R))
    (h : ∀ w ∈ ball (0 : ℂ) R, ‖f w‖ ≤ M) (hz : ‖z‖ < R) (h0 : z ≠ 0) :
    ‖difference f n z - coeff f n‖ ≤ error M R n z := by
  have hR := (norm_nonneg _).trans_lt hz
  have hs := (hasSum_geometric_of_lt_one (div_nonneg (norm_nonneg _) hR.le)
    ((div_lt_one hR).mpr hz)).mul_left (M / R^n * (‖z‖ / R))
  refine (difference_error_sum n hf hz h0).norm_le_of_bounded hs ?_
  intro k
  rw [norm_div,norm_mul,norm_pow,norm_pow]
  refine le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (formula_109 hR hf h _) (by positivity)) (by positivity)) ?_
  have hzn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  rw [pow_add R k,pow_add ‖z‖ k,pow_succ R n,pow_succ ‖z‖ n,div_pow]
  exact le_of_eq (by field_simp)

end ANNS.ChapterIII.Hartogs
