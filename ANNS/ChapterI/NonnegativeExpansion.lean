module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Tactic

/-! # Nonnegative leading terms: ANNS Mini-Exercise I.4.4

We follow the scaling argument in Appendix pp. 802–803. Circle Fourier
coefficients provide the angular orthogonality used there in polar coordinates.
-/

@[expose] public section

open Set Filter MeasureTheory Asymptotics
open scoped Topology ComplexConjugate

namespace ANNS.NonnegativeExpansion

/-- The homogeneous polynomial in `w` and its conjugate in ANNS I.4.4. -/
noncomputable def leading (n : ℕ) (c : Fin (n + 1) → ℂ) (z : ℂ) : ℂ :=
  ∑ p : Fin (n + 1), c p * z ^ p.val * star z ^ (n - p.val)

theorem leading_mul_real (n : ℕ) (c : Fin (n + 1) → ℂ) (t : ℝ) (z : ℂ) :
    leading n c ((t : ℂ) * z) = (t : ℂ) ^ n * leading n c z := by
  unfold leading
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  calc
    c p * ((t : ℂ) * z) ^ p.val * star ((t : ℂ) * z) ^ (n - p.val) =
        (t : ℂ) ^ p.val * (t : ℂ) ^ (n - p.val) *
          (c p * z ^ p.val * star z ^ (n - p.val)) := by
            have hstar : star (t : ℂ) = (t : ℂ) := by simp
            simp only [mul_pow, star_mul, hstar]
            ring
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ p.isLt)]

theorem continuous_leading (n : ℕ) (c : Fin (n + 1) → ℂ) :
    Continuous (leading n c) := by unfold leading; fun_prop

/-- The rescaled nonnegative function tends to its leading homogeneous term. -/
theorem leading_limit {n : ℕ} {c : Fin (n + 1) → ℂ} {Φ : ℂ → ℝ}
    (hO : (fun z => (Φ z : ℂ) - leading n c z) =O[𝓝 0]
      (fun z : ℂ => ‖z‖ ^ (n + 1))) (z : ℂ) :
    Tendsto (fun t : ℝ => ((Φ ((t : ℂ) * z) / t ^ n : ℝ) : ℂ))
      (𝓝[>] 0) (𝓝 (leading n c z)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp hO
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htz : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp ht0 |>.mul_const z
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
      ‖((Φ ((t : ℂ) * z) / t ^ n : ℝ) : ℂ) - leading n c z‖ ≤
        (C * ‖z‖ ^ (n + 1)) * t := by
    filter_upwards [htz.eventually hC, self_mem_nhdsWithin] with t he ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt ht : t ≠ 0)
    have hid : ((Φ ((t : ℂ) * z) / t ^ n : ℝ) : ℂ) - leading n c z =
        ((Φ ((t : ℂ) * z) : ℂ) - leading n c ((t : ℂ) * z)) / (t : ℂ) ^ n := by
      rw [leading_mul_real]
      push_cast
      field_simp
    rw [hid, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    have he' : ‖(Φ ((t : ℂ) * z) : ℂ) - leading n c ((t : ℂ) * z)‖ ≤
        C * ‖(t : ℂ) * z‖ ^ (n + 1) := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)] using he
    calc
      _ ≤ C * ‖(t : ℂ) * z‖ ^ (n + 1) / t ^ n :=
        div_le_div_of_nonneg_right he' (pow_nonneg ht.le _)
      _ = _ := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_pow]
        apply (div_eq_iff (pow_ne_zero n (ne_of_gt ht))).mpr
        rw [pow_succ]
        ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hbound
    (by simpa using tendsto_const_nhds.mul ht0)

/-- Nonnegativity of the leading term follows from the original local expansion. -/
theorem leading_nonneg {n : ℕ} {c : Fin (n + 1) → ℂ} {Φ : ℂ → ℝ}
    (hΦ : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ Φ z)
    (hO : (fun z => (Φ z : ℂ) - leading n c z) =O[𝓝 0]
      (fun z : ℂ => ‖z‖ ^ (n + 1))) (z : ℂ) :
    0 ≤ (leading n c z).re ∧ (leading n c z).im = 0 := by
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have htz : Tendsto (fun t : ℝ => (t : ℂ) * z) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto 0).comp ht0 |>.mul_const z
  have hlim := leading_limit hO z
  constructor
  · apply ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp hlim)
    filter_upwards [htz.eventually hΦ, self_mem_nhdsWithin] with t h ht
    simpa only [Function.comp_def, Complex.ofReal_re] using div_nonneg h (pow_nonneg ht.le n)
  · apply tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp hlim)
    simpa only [Function.comp_def, Complex.ofReal_im] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))

/-- Angular frequency of the `p`-th homogeneous monomial. -/
def frequency (n : ℕ) (p : Fin (n + 1)) : ℤ := 2 * (p.val : ℤ) - n

theorem frequency_injective (n : ℕ) : Function.Injective (frequency n) := by
  intro p q h
  apply Fin.ext
  dsimp [frequency] at h
  omega

theorem fourier_pow (m : ℤ) (k : ℕ) (θ : AddCircle (1 : ℝ)) :
    fourier m θ ^ k = fourier ((k : ℤ) * m) θ := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ih, ← fourier_add]
      have he : (k : ℤ) * m + m = ((k + 1 : ℕ) : ℤ) * m := by push_cast; ring
      rw [he]

/-- Restriction of the homogeneous polynomial to the unit circle. -/
noncomputable def onCircle (n : ℕ) (c : Fin (n + 1) → ℂ) (θ : AddCircle (1 : ℝ)) : ℂ :=
  leading n c (fourier 1 θ)

theorem continuous_onCircle (n : ℕ) (c : Fin (n + 1) → ℂ) : Continuous (onCircle n c) :=
  (continuous_leading n c).comp (map_continuous (fourier 1))

theorem onCircle_eq_sum (n : ℕ) (c : Fin (n + 1) → ℂ) :
    onCircle n c = ∑ p : Fin (n + 1), (fun θ : AddCircle (1 : ℝ) => c p * fourier (frequency n p) θ) := by
  funext θ
  simp only [onCircle, leading, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro p _
  have hs : star (fourier 1 θ) = fourier (-1) θ := by rw [fourier_neg]; rfl
  rw [hs, fourier_pow, fourier_pow, mul_assoc, ← fourier_add]
  have he : (p.val : ℤ) * 1 + ((n - p.val : ℕ) : ℤ) * (-1) = frequency n p := by
    dsimp [frequency]
    have := p.isLt
    omega
  rw [he]

theorem fourierCoeff_onCircle (n : ℕ) (c : Fin (n + 1) → ℂ) (k : ℤ) :
    fourierCoeff (onCircle n c) k =
      ∑ p : Fin (n + 1), c p * (Pi.single (frequency n p) (1 : ℂ) : ℤ → ℂ) k := by
  have hi (p : Fin (n + 1)) : Integrable
      (fun θ : AddCircle (1 : ℝ) => c p * fourier (frequency n p) θ) AddCircle.haarAddCircle :=
    (continuous_const.mul (map_continuous (fourier (frequency n p)))).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hs := congrFun (fourierCoeff.sum Finset.univ
    (fun p : Fin (n + 1) => fun θ : AddCircle (1 : ℝ) => c p * fourier (frequency n p) θ)
    (fun p _ => hi p)) k
  rw [onCircle_eq_sum]
  simpa only [Finset.sum_apply, fourierCoeff.const_mul, fourierCoeff_fourier] using hs

/-- Every original coefficient is recovered, including the extreme frequencies. -/
theorem coefficient_eq_fourierCoeff (n : ℕ) (c : Fin (n + 1) → ℂ) (p : Fin (n + 1)) :
    fourierCoeff (onCircle n c) (frequency n p) = c p := by
  classical
  rw [fourierCoeff_onCircle, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    simp [Ne.symm ((frequency_injective n).ne hqp)]
  · simp

theorem coefficients_zero_of_onCircle_zero {n : ℕ} {c : Fin (n + 1) → ℂ}
    (h : ∀ θ, onCircle n c θ = 0) : ∀ p, c p = 0 := by
  intro p
  rw [← coefficient_eq_fourierCoeff n c p]
  simp [fourierCoeff, h]

/-- Odd-degree leading terms vanish because both `z` and `-z` have nonnegative values. -/
theorem odd_coefficients_zero {n : ℕ} {c : Fin (n + 1) → ℂ}
    (hn : Odd n) (h : ∀ z, 0 ≤ (leading n c z).re ∧ (leading n c z).im = 0) :
    ∀ p, c p = 0 := by
  have hz (z : ℂ) : leading n c z = 0 := by
    have hneg : leading n c (-z) = -leading n c z := by
      simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
        hn.neg_one_pow, neg_mul, one_mul] using leading_mul_real n c (-1) z
    have ha := (h z).1
    have hb := (h (-z)).1
    rw [hneg, Complex.neg_re] at hb
    apply Complex.ext
    · simpa using (show (leading n c z).re = 0 by linarith)
    · simpa using (h z).2
  exact coefficients_zero_of_onCircle_zero (fun θ => hz (fourier 1 θ))

/-- Index of the central coefficient, used when the degree is even. -/
def middle (n : ℕ) : Fin (n + 1) := ⟨n / 2, by omega⟩

theorem frequency_middle {n : ℕ} (hn : Even n) : frequency n (middle n) = 0 := by
  obtain ⟨k, hk⟩ := hn
  dsimp [frequency, middle]
  omega

/-- Angular integration extracts precisely the central coefficient. -/
theorem integral_onCircle_eq_middle {n : ℕ} (hn : Even n) (c : Fin (n + 1) → ℂ) :
    (∫ θ, onCircle n c θ ∂AddCircle.haarAddCircle) = c (middle n) := by
  have h := coefficient_eq_fourierCoeff n c (middle n)
  rw [frequency_middle hn] at h
  simpa [fourierCoeff] using h

/-- The even-degree conclusion, including vanishing when the central coefficient is zero. -/
theorem even_middle_nonneg {n : ℕ} {c : Fin (n + 1) → ℂ} (hn : Even n)
    (h : ∀ z, 0 ≤ (leading n c z).re ∧ (leading n c z).im = 0) :
    0 ≤ (c (middle n)).re ∧ (c (middle n)).im = 0 ∧
      (c (middle n) = 0 → ∀ p, c p = 0) := by
  have hi : Integrable (onCircle n c) AddCircle.haarAddCircle :=
    (continuous_onCircle n c).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hr : (∫ θ, (onCircle n c θ).re ∂AddCircle.haarAddCircle) = (c (middle n)).re := by
    rw [← RCLike.re_eq_complex_re, integral_re hi, integral_onCircle_eq_middle hn]
  have him (θ : AddCircle (1 : ℝ)) : (onCircle n c θ).im = 0 := (h (fourier 1 θ)).2
  have hnonneg (θ : AddCircle (1 : ℝ)) : 0 ≤ (onCircle n c θ).re := (h (fourier 1 θ)).1
  refine ⟨?_, ?_, ?_⟩
  · rw [← hr]
    exact integral_nonneg hnonneg
  · rw [← integral_onCircle_eq_middle hn c, ← RCLike.im_eq_complex_im, ← integral_im hi]
    simp only [RCLike.im_eq_complex_im, him, integral_zero]
  · intro hc
    have hz : (∫ θ, (onCircle n c θ).re ∂AddCircle.haarAddCircle) = 0 := by
      rw [hr, hc, Complex.zero_re]
    have hiR : Integrable (fun θ => (onCircle n c θ).re) AddCircle.haarAddCircle := by
      simpa only [RCLike.re_eq_complex_re] using hi.re
    have hae := (integral_eq_zero_iff_of_nonneg hnonneg hiR).mp hz
    have hall := ((Complex.continuous_re.comp (continuous_onCircle n c)).ae_eq_iff_eq
      AddCircle.haarAddCircle continuous_const).mp hae
    apply coefficients_zero_of_onCircle_zero
    intro θ
    apply Complex.ext
    · exact congrFun hall θ
    · exact him θ

end ANNS.NonnegativeExpansion

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.4.4(i), directly from the local nonnegative expansion. -/
theorem mini_exercise_4_4_i {n : ℕ} {c : Fin (n + 1) → ℂ} {Φ : ℂ → ℝ}
    (hΦ : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ Φ z)
    (hO : (fun z => (Φ z : ℂ) - NonnegativeExpansion.leading n c z) =O[𝓝 0]
      (fun z : ℂ => ‖z‖ ^ (n + 1))) (hn : Odd n) : ∀ p, c p = 0 :=
  NonnegativeExpansion.odd_coefficients_zero hn (NonnegativeExpansion.leading_nonneg hΦ hO)

/-- ANNS Mini-Exercise I.4.4(ii), including reality of the central coefficient. -/
theorem mini_exercise_4_4_ii {n : ℕ} {c : Fin (n + 1) → ℂ} {Φ : ℂ → ℝ}
    (hΦ : ∀ᶠ z in 𝓝 (0 : ℂ), 0 ≤ Φ z)
    (hO : (fun z => (Φ z : ℂ) - NonnegativeExpansion.leading n c z) =O[𝓝 0]
      (fun z : ℂ => ‖z‖ ^ (n + 1))) (hn : Even n) :
    0 ≤ (c (NonnegativeExpansion.middle n)).re ∧
      (c (NonnegativeExpansion.middle n)).im = 0 ∧
      (c (NonnegativeExpansion.middle n) = 0 → ∀ p, c p = 0) :=
  NonnegativeExpansion.even_middle_nonneg hn (NonnegativeExpansion.leading_nonneg hΦ hO)

end ANNS.ChapterI
