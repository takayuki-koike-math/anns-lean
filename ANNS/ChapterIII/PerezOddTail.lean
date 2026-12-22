module

public import ANNS.ChapterIII.PerezOddSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # ANNS III.3.23(i). Logarithmic bound on the negative-power tail

Cauchy–Schwarz with weights n+1 and the real logarithm series gives
the estimate on p. 577 for every finite subsum, hence for the full tail.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M : ℝ} {z : ℂ}

/-- The estimate holds on every finite set of indices with the same constant. -/
theorem finite_log_bound {b : ℕ → ℂ} (hz : 1 < ‖z‖) (hM : 0 ≤ M)
    (s : Finset ℕ) (hw : ∑ n ∈ s, ((n : ℝ) + 1) * ‖b n‖ ^ 2 ≤ M ^ 2) :
    ∑ n ∈ s, ‖b n * z⁻¹ ^ (n+1)‖ ≤ M * Real.sqrt (-Real.log (1 - (‖z‖⁻¹) ^ 2)) := by
  let r := (‖z‖⁻¹) ^ 2
  have hr₀ : 0 ≤ r := sq_nonneg _
  have hr : |r| < 1 := by
    rw [abs_of_nonneg hr₀]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hz) two_ne_zero
  let a (n : ℕ) := r ^ (n+1) / ((n : ℝ) + 1)
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hs : HasSum a (-Real.log (1 - r)) := Real.hasSum_pow_div_log_of_abs_lt_one hr
  have he := (hs.summable.sum_le_tsum s (fun n _ => ha n)).trans_eq hs.tsum_eq
  have hsum := Finset.sum_nonneg (s := s) (fun n _ => ha n)
  have hlog := hsum.trans he
  have hmul := mul_le_mul hw he hsum (sq_nonneg _)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt hlog]
  apply le_trans _ hmul
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => by positivity) (fun n _ => ha n)
  intro n _
  apply le_of_eq
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [norm_mul, norm_pow, norm_inv, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul]
  unfold a r
  field_simp

/-- The last display on p. 577, using the summability and bound in (264). -/
theorem laurent_tail_bound (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hs : K ⊆ closedBall 0 M) (hz : 1 < ‖z‖)
    (hsum : Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2))
    (hw : (∑' n : ℕ, ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ≤ ‖regularPart h 0‖ ^ 2) :
    ‖h z - z * regularPart h 0 - laurentCoeff h 0‖ ≤
      M * Real.sqrt (-Real.log (1 - (‖z‖⁻¹) ^ 2)) := by
  obtain ⟨hc,hM⟩ := hh.growth_closed hk hs
  apply le_of_tendsto ((hh.laurent_tail hk hz).tendsto_sum_nat.norm)
  filter_upwards with N
  apply le_trans (norm_sum_le _ _)
  apply finite_log_bound (b := fun n => laurentCoeff h (n+1)) hz (hc.le.trans hM)
  refine le_trans ?_ (hw.trans (pow_le_pow_left₀ hc.le hM 2))
  exact hsum.sum_le_tsum _ (fun _ _ => by positivity)

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
