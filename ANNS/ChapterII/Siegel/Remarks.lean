module

public import ANNS.ChapterII.Siegel.SiegelMajorantTheorem
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Scaling and coefficient comparison in ANNS II §1

The arguments for Remark II.1.3 and Lemma II.1.5 use only positivity of the
divisors. In particular, neither argument invokes the convergence theorem.
-/

namespace SiegelMajorant

/-- Remark II.1.3, p. 209. For equal parameters the coefficients of
`K A(u/K)` agree with the normalized solution with both parameters one. -/
public theorem remark_II_1_3_coeff (e : ℕ → ℝ) (K : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (hK : 0 < K) (n : ℕ) :
    scaledMagnitude K (majorantSolutionSequence e K K) n =
      majorantSolutionSequence e 1 1 n := by
  let a := majorantSolutionSequence e K K
  refine majorantSolutionSequence_unique e (scaledMagnitude K a) 1 1 he ?_ ?_ ?_ n
  · simp only [scaledMagnitude, a, majorantSolutionSequence_zero, mul_zero, zero_mul]
  · have ha : a 1 = 1 := majorantSolutionSequence_one e K K
    rw [scaledMagnitude, ha, mul_one, pow_one, one_div, mul_inv_cancel₀ hK.ne']
  · intro k hk
    have ha : e (k - 1) * a k = weightedCoefficientSum K K a k :=
      majorantSolutionSequence_eq e K K he k hk
    calc
      _ = (K * (e (k - 1) * a k)) * (1 / K) ^ k := by
        rw [scaledMagnitude]
        ring
      _ = (K * weightedCoefficientSum K K a k) * (1 / K) ^ k := by rw [ha]
      _ = coefficientSum (scaledMagnitude K a) k := by
        simp only [coefficientSum, weightedCoefficientSum, Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro xs hx
        obtain ⟨hlen, hsum, _⟩ := (coefficient_mem_partitions k xs).mp hx
        have hp : K ^ xs.length = K * (K * K ^ (xs.length - 2)) := by
          calc
            _ = K ^ (2 + (xs.length - 2)) :=
              congrArg (fun j : ℕ => K ^ j) (by omega)
            _ = _ := by rw [pow_add]; ring
        rw [scaledMagnitude_product, hsum, hp]
        ring
      _ = _ := by simp only [weightedCoefficientSum, one_pow, one_mul, coefficientSum]

/-- Remark II.1.3. Absolute summability at radius ρ for the normalized
solution implies absolute summability at ρ / max R M for arbitrary positive
parameters. The comparison uses the scaled recurrence directly. -/
public theorem remark_II_1_3 (e : ℕ → ℝ) (R M : ℝ)
    (he : ∀ j : ℕ, 0 < j → 0 < e j) (hR : 0 < R) (hM : 0 < M)
    (ρ : ℝ) (hρ : 0 < ρ)
    (hs : Summable (fun n : ℕ =>
      ‖PowerSeries.coeff n (complexMajorantSolution e 1 1)‖ * ρ ^ n)) :
    0 < ρ / max R M ∧ Summable (fun n : ℕ =>
      ‖PowerSeries.coeff n (complexMajorantSolution e R M)‖ * (ρ / max R M) ^ n) := by
  let K := max R M
  have hRK : R ≤ K := le_max_left _ _
  have hMK : M ≤ K := le_max_right _ _
  have hK : 0 < K := lt_of_lt_of_le hR hRK
  have hq : 0 ≤ 1 / K := div_nonneg zero_le_one hK.le
  refine ⟨div_pos hρ hK, ?_⟩
  obtain ⟨h0, h1, ha⟩ := formalMajorantSolution_spec e R M he
  let c := fun n : ℕ => |PowerSeries.coeff n (formalMajorantSolution e R M)|
  have hc : ∀ j : ℕ, 0 < j → 0 ≤ c j := fun _ _ => abs_nonneg _
  have hrec := scaledMagnitude_recurrence e c R M K hR.le hM.le hK hRK hMK hc
    (formal_equation_magnitude e R M _ h0 he hR.le hM.le ha)
  have hd (n : ℕ) : 0 ≤ scaledMagnitude K c n := by
    rw [scaledMagnitude]
    exact mul_nonneg (mul_nonneg hK.le (abs_nonneg _)) (pow_nonneg hq _)
  have bound (n : ℕ) : scaledMagnitude K c n ≤ majorantSolutionSequence e 1 1 n := by
    refine Nat.lt_wfRel.wf.induction
      (C := fun j => scaledMagnitude K c j ≤ majorantSolutionSequence e 1 1 j)
      n (fun k ih => ?_)
    by_cases hk0 : k = 0
    · subst k
      simp [scaledMagnitude, c, h0, majorantSolutionSequence_zero]
    by_cases hk1 : k = 1
    · subst k
      have hc1 : c 1 = 1 := by simp [c, h1]
      rw [scaledMagnitude, hc1, mul_one, pow_one, one_div, mul_inv_cancel₀ hK.ne',
        majorantSolutionSequence_one]
    have hk : 2 ≤ k := by omega
    have hle : e (k - 1) * scaledMagnitude K c k ≤
        e (k - 1) * majorantSolutionSequence e 1 1 k := by
      rw [majorantSolutionSequence_eq e 1 1 he k hk]
      refine le_trans (hrec k hk) ?_
      simp only [coefficientSum, weightedCoefficientSum, one_pow, one_mul]
      apply Finset.sum_le_sum
      intro xs hx
      exact spine_vertex_mono _ _ xs (fun j _ => hd j)
        (fun j hj => ih j (coefficient_part_lt k xs hx j hj).2)
    by_contra h
    exact (not_lt_of_ge hle) (mul_lt_mul_of_pos_left (lt_of_not_ge h) (he _ (by omega)))
  have hs' : Summable (fun n : ℕ => |majorantSolutionSequence e 1 1 n| * ρ ^ n) := by
    simpa only [complexMajorantSolution_coeff, Complex.norm_real, Real.norm_eq_abs] using hs
  have hscaled : Summable (fun n : ℕ => c n * (ρ / K) ^ n) := by
    refine (hs'.mul_left (1 / K)).of_nonneg_of_le
      (fun n => mul_nonneg (abs_nonneg _) (pow_nonneg (div_pos hρ hK).le n)) ?_
    intro n
    calc
      c n * (ρ / K) ^ n = (1 / K) * (scaledMagnitude K c n * ρ ^ n) := by
        rw [show ρ / K = (1 / K) * ρ by ring, mul_pow, scaledMagnitude]
        calc
          _ = ((1 / K) * K) * (c n * ((1 / K) ^ n * ρ ^ n)) := by
            rw [one_div, inv_mul_cancel₀ hK.ne', one_mul]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_trans (bound n) (le_abs_self _))
          (pow_nonneg hρ.le n)) hq
  simpa only [c, K, formalMajorantSolution_coeff, complexMajorantSolution_coeff,
    Complex.norm_real, Real.norm_eq_abs] using hscaled

/-- Lemma II.1.5, p. 212. The two formal equations (63) and (64) with the
given initial coefficients imply (68) for every positive index. -/
public theorem lemma_II_1_5 (e : ℕ → ℝ) (he : ∀ j : ℕ, 0 < j → 0 < e j)
    (A : PowerSeries ℂ) (B : PowerSeries ℝ)
    (hA0 : PowerSeries.coeff 0 A = 0) (hA1 : PowerSeries.coeff 1 A = 1)
    (hA : complexFormalMajorantLHS (fun j => (e j : ℂ)) A = A ^ 2 * (1 - A)⁻¹)
    (hB0 : PowerSeries.coeff 0 B = 0) (hB1 : PowerSeries.coeff 1 B = 1)
    (hB : B - PowerSeries.X = B ^ 2 * (1 - B)⁻¹)
    (k : ℕ) (hk : 0 < k) :
    ‖PowerSeries.coeff k A‖ ≤ PowerSeries.coeff k B * deltaSequence e k := by
  have hA' : complexFormalMajorantLHS (fun j => (e j : ℂ)) A =
      PowerSeries.C ((1 : ℝ) : ℂ) * (A ^ 2 * (1 - PowerSeries.C ((1 : ℝ) : ℂ) * A)⁻¹) := by
    simpa only [Complex.ofReal_one, map_one, one_mul] using hA
  rw [complexMajorantSolution_unique e 1 1 he A hA0 hA1 hA']
  have hB' : B - PowerSeries.X =
      PowerSeries.C (1 : ℝ) * (B ^ 2 * (1 - PowerSeries.C (1 : ℝ) * B)⁻¹) := by
    simpa only [map_one, one_mul] using hB
  have hb (n : ℕ) (hn : 2 ≤ n) :
      PowerSeries.coeff n B = coefficientSum (fun j => PowerSeries.coeff j B) n := by
    have h := congrArg (fun P : PowerSeries ℝ => PowerSeries.coeff n P) hB'
    have hx : PowerSeries.coeff n (PowerSeries.X : PowerSeries ℝ) = 0 := by
      rw [PowerSeries.coeff_X]
      split
      · omega
      · rfl
    rw [map_sub, hx, sub_zero, formal_weighted_coeff B hB0 1 1 n] at h
    simpa only [weightedCoefficientSum, one_pow, one_mul, coefficientSum] using h
  obtain ⟨h0, h1, ha⟩ := formalMajorantSolution_spec e 1 1 he
  let c := fun n : ℕ => |PowerSeries.coeff n (formalMajorantSolution e 1 1)|
  have hc1 : c 1 = 1 := by simp [c, h1]
  have hc (n : ℕ) (hn : 2 ≤ n) : e (n - 1) * c n ≤ coefficientSum c n := by
    simpa only [c, weightedCoefficientSum, one_pow, one_mul, coefficientSum] using
      formal_equation_magnitude e 1 1 _ h0 he zero_le_one zero_le_one ha n hn
  have hbound := coefficient_majorant_bound e c (fun j => PowerSeries.coeff j B)
    he (fun _ _ => abs_nonneg _) hc1 hB1 hb hc k hk
  simpa only [c, formalMajorantSolution_coeff, complexMajorantSolution_coeff,
    Complex.norm_real, Real.norm_eq_abs] using hbound

end SiegelMajorant
