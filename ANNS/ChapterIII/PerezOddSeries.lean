module

public import ANNS.ChapterIII.PerezOddLaurent

/-! # ANNS III.3.22. Reduction of (264) to the finite area estimate

For h(z) = c z + b₀ + ∑ bₘ z⁻ᵐ, the normalized remainder is
B(t) = (b₀ + b₁ t + …) / c. Its derivative has nth Taylor coefficient
(n+1) bₙ₊₁ / c. The finite area bounds imply both summability and the
numerical bound for the infinite series.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function Set Metric Filter
open scoped Topology Classical

namespace ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic

variable {K : Set ℂ} {h : OpenPartialHomeomorph ℂ ℂ} {M c : ℝ}

/-- The single-term specialization used for the odd exterior map. -/
theorem first_of_area
    (bound : ∀ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) →
      InjOn (fun z : ℂ => z + (B z⁻¹ - B 0)) {z : ℂ | 1 < ‖z‖} →
      ∀ N : ℕ, (∑ n ∈ Finset.range N,
        ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / ((n : ℝ) + 1)) ≤ 1)
    (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F (ball 0 1)) (hf : F 0 = 1)
    (hi : InjOn (fun z : ℂ => z * F z⁻¹) {z : ℂ | 1 < ‖z‖}) :
    ‖deriv (dslope F 0) 0‖ ≤ 1 := by
  have hd' := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hd
  have hi' := normalize_injective (hf ▸ one_ne_zero : F 0 ≠ 0) hi
  simp only [hf, div_one] at hi'
  have h1 := bound (dslope F 0) hd' hi' 1
  simp only [Finset.sum_range_one, iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    Nat.cast_zero, zero_add] at h1
  nlinarith

theorem weighted_term (h : OpenPartialHomeomorph ℂ ℂ) (n : ℕ) :
    ‖iteratedDeriv n (deriv (fun t => dslope (regularPart h) 0 t / regularPart h 0)) 0 /
        (n.factorial : ℂ)‖ ^ 2 / ((n : ℝ) + 1) =
      ((n : ℝ) + 1) * ‖laurentCoeff h (n + 1)‖ ^ 2 / ‖regularPart h 0‖ ^ 2 := by
  rw [← iteratedDeriv_succ', iteratedDeriv_div_const, laurentCoeff, Nat.factorial_succ]
  simp only [norm_div, Complex.norm_natCast]
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  by_cases hc : ‖regularPart h 0‖ = 0
  · simp [hc]
  field_simp

theorem weighted_finite_of_area (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (bound : ∀ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) →
      InjOn (fun z : ℂ => z + (B z⁻¹ - B 0)) {z : ℂ | 1 < ‖z‖} →
      ∀ N : ℕ, (∑ n ∈ Finset.range N,
        ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / ((n : ℝ) + 1)) ≤ 1)
    (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2 ≤ ‖regularPart h 0‖ ^ 2 := by
  obtain ⟨hd,hu⟩ := hh.regularPart_unit hk
  have hc := hu 0 (mem_ball_self zero_lt_one)
  have hb := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) zero_lt_one)).mpr hd
  have hN := bound _ (hb.div_const (regularPart h 0))
    (normalize_injective hc hh.regularPart_injective) N
  simp only [weighted_term, ← Finset.sum_div] at hN
  exact (div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hc))).mp hN

theorem weighted_sum_of_area (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (bound : ∀ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) →
      InjOn (fun z : ℂ => z + (B z⁻¹ - B 0)) {z : ℂ | 1 < ‖z‖} →
      ∀ N : ℕ, (∑ n ∈ Finset.range N,
        ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / ((n : ℝ) + 1)) ≤ 1) :
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ∧
    (∑' n : ℕ, ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ≤ ‖regularPart h 0‖ ^ 2 := by
  have hn (n : ℕ) : 0 ≤ ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2 := by positivity
  have hs := hh.weighted_finite_of_area hk bound
  exact ⟨summable_of_sum_range_le hn hs, Real.tsum_le_of_sum_range_le hn hs⟩

/-- All estimates in (264). For a normalized map c is its positive leading
coefficient. The argument also works with its modulus for any rotation. -/
theorem lemma_3_22_of_area (hh : ExteriorHolomorphic K h) (hk : 0 ∈ K)
    (hs : K ⊆ closedBall 0 M) (hc : ‖regularPart h 0‖ = c)
    (bound : ∀ B : ℂ → ℂ, DifferentiableOn ℂ B (ball 0 1) →
      InjOn (fun z : ℂ => z + (B z⁻¹ - B 0)) {z : ℂ | 1 < ‖z‖} →
      ∀ N : ℕ, (∑ n ∈ Finset.range N,
        ‖iteratedDeriv n (deriv B) 0 / (n.factorial : ℂ)‖ ^ 2 / ((n : ℝ) + 1)) ≤ 1) :
    Metric.diam K / 4 ≤ c ∧ c ≤ M ∧ ‖laurentCoeff h 0‖ ≤ 2 * c ∧
    Summable (fun n : ℕ => ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ∧
    (∑' n : ℕ, ((n : ℝ) + 1) * ‖laurentCoeff h (n+1)‖ ^ 2) ≤ c ^ 2 := by
  obtain ⟨h0,hD⟩ := hh.diameter_of_first hk (first_of_area bound)
  rw [← hc, laurent_zero]
  exact ⟨by linarith, (hh.growth_closed hk hs).2, h0, hh.weighted_sum_of_area hk bound⟩

end ANNS.ChapterIII.Dynamics.Perez.ExteriorHolomorphic
