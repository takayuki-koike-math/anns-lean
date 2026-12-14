module

public import Mathlib.Dynamics.Circle.RotationNumber.TranslationNumber
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Tactic

/-!
# ANNS III.3.2: the translation-number statements on lifts

`CircleDeg1Lift` is mathlib's monotone map of the real line commuting with translation by 1.
Units represent increasing homeomorphism lifts. The wrappers below verify the lift-level
parts of the book, including continuity for uniformly converging lifts. The companion
module `ANNS.ChapterIII.CircleMaps` proves descent to `ℝ/ℤ`, independence of the lift,
and circle-level convergence, including the explicit bridge to `U(1)`.
-/

@[expose] public section

open Filter Topology Function

namespace ANNS.ChapterIII

/-- ANNS Lemma III.3.2: existence of the translation-number limit, independent of the base point. -/
theorem lemma_3_2_limit (f : CircleDeg1Lift) (x : ℝ) :
    Tendsto (fun n : ℕ => ((f ^ n) x - x) / n) atTop (𝓝 f.translationNumber) :=
  f.tendsto_translationNumber x

/-- ANNS Lemma III.3.2: the error bound at the origin. -/
theorem lemma_3_2_error_zero (f : CircleDeg1Lift) (n : ℕ) :
    |(f ^ n) 0 - n * f.translationNumber| ≤ 1 :=
  f.dist_pow_map_zero_mul_translationNumber_le n

/-- ANNS Lemma III.3.2: the uniform error bound at every base point. -/
theorem lemma_3_2_error (f : CircleDeg1Lift) (x : ℝ) (n : ℕ) :
    |(f ^ n) x - x - n * f.translationNumber| ≤ 1 := by
  let h := CircleDeg1Lift.translate (Multiplicative.ofAdd x)
  have hbound := (↑h⁻¹ * f * ↑h : CircleDeg1Lift).dist_pow_map_zero_mul_translationNumber_le n
  simpa [h, Real.dist_eq, Units.conj_pow', sub_eq_neg_add, add_comm, add_left_comm] using hbound

/-- ANNS Lemma III.3.2: iteration multiplies the translation number. -/
theorem lemma_3_2_iterate (f : CircleDeg1Lift) (n : ℕ) :
    (f ^ n).translationNumber = n * f.translationNumber :=
  f.translationNumber_pow n

/-- ANNS Lemma III.3.2: conjugacy invariance, before reduction modulo integers. -/
theorem lemma_3_2_conjugacy (h : CircleDeg1Liftˣ) (f : CircleDeg1Lift) :
    (↑h * f * ↑h⁻¹).translationNumber = f.translationNumber :=
  CircleDeg1Lift.translationNumber_conj_eq h f

/-- ANNS Lemma III.3.2: rigid translations have their stated translation number. -/
theorem lemma_3_2_translation (θ : ℝ) :
    (CircleDeg1Lift.translate (Multiplicative.ofAdd θ) : CircleDeg1Lift).translationNumber = θ :=
  CircleDeg1Lift.translationNumber_translate θ

/-- ANNS Lemma III.3.2: rational translation number iff a point returns modulo an integer.
This is the lift-level periodic point criterion, with numerator and denominator explicit. -/
theorem lemma_3_2_periodic (f : CircleDeg1Lift) (hf : Continuous f)
    (m : ℤ) (n : ℕ) (hn : 0 < n) :
    f.translationNumber = (m : ℝ) / n ↔ ∃ x, (f ^ n) x = x + m :=
  f.translationNumber_eq_rat_iff hf hn

/-- Changing a lift by an integer adds that integer to its translation number. -/
theorem lemma_3_2_integer_shift (f : CircleDeg1Lift) (m : ℤ) :
    ((CircleDeg1Lift.translate (Multiplicative.ofAdd (m : ℝ)) : CircleDeg1Lift) * f).translationNumber =
      (m : ℝ) + f.translationNumber := by
  have hcomm : Commute
      (CircleDeg1Lift.translate (Multiplicative.ofAdd (m : ℝ)) : CircleDeg1Lift) f := by
    ext x
    simp [CircleDeg1Lift.mul_apply, CircleDeg1Lift.map_int_add]
  rw [CircleDeg1Lift.translationNumber_mul_of_commute hcomm,
    CircleDeg1Lift.translationNumber_translate]

/-- The finite-iterate approximation gives continuity of translation numbers.
This lemma isolates the precise convergence hypothesis needed by the argument. -/
theorem translationNumber_tendsto_of_iterates {F : ℕ → CircleDeg1Lift} {f : CircleDeg1Lift}
    (h : ∀ n : ℕ, Tendsto (fun j => ((F j) ^ n) 0) atTop (𝓝 ((f ^ n) 0))) :
    Tendsto (fun j => (F j).translationNumber) atTop (𝓝 f.translationNumber) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_nat_gt (4 / ε)
  have hnpos : (0 : ℝ) < n := lt_trans (div_pos (by norm_num) hε) hn
  have hnε : 4 < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  have hδ : 0 < ε * n / 2 := div_pos (mul_pos hε hnpos) (by norm_num)
  filter_upwards [Metric.tendsto_nhds.mp (h n) _ hδ] with j hj
  rw [Real.dist_eq] at hj ⊢
  have h₁ := abs_le.mp (lemma_3_2_error_zero (F j) n)
  have h₂ := abs_le.mp (lemma_3_2_error_zero f n)
  have h₃ := abs_lt.mp hj
  apply abs_lt.mpr
  constructor <;> nlinarith

/-- ANNS III.3.2, continuity for uniformly converging real lifts.
See `CircleMaps` for the normalized lifts that yield circle-level continuity. -/
theorem lemma_3_2_continuity_lifts {F : ℕ → CircleDeg1Lift} {f : CircleDeg1Lift}
    (hf : Continuous f) (hF : TendstoUniformly (fun j => (F j : ℝ → ℝ)) f atTop) :
    Tendsto (fun j => (F j).translationNumber) atTop (𝓝 f.translationNumber) := by
  apply translationNumber_tendsto_of_iterates
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    simpa [pow_succ', CircleDeg1Lift.mul_apply] using hF.tendsto_comp hf.continuousAt ih

end ANNS.ChapterIII
