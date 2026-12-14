module

public import ANNS.ChapterI.HilbertSerre
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Rational expressions for Hilbert series

Over `ℤ`, division means multiplication by the canonical inverse of a series
with constant coefficient one. The standard-degree formula is also transported
to `ℚ` for the Hilbert-polynomial calculation.
-/

@[expose] public noncomputable section

namespace ANNS.Hilbert

/-- The weighted denominator in Hilbert--Serre's formula. -/
def denominator {m : ℕ} (w : Fin m → ℕ) : Polynomial ℤ :=
  ∏ i, (1 - Polynomial.X ^ w i)

/-- Positive weights make the denominator's constant coefficient equal to one. -/
theorem denominator_constantCoeff {m : ℕ} (w : Fin m → ℕ) (hw : ∀ i, w i ≠ 0) :
    PowerSeries.constantCoeff (denominator w : PowerSeries ℤ) = 1 := by
  simp [denominator, Polynomial.coeff_zero_prod, hw, Ne.symm]

/-- A cleared denominator gives the actual integer-coefficient rational expression. -/
theorem HasNumerator.rational {H : PowerSeries ℤ} {m : ℕ} {w : Fin m → ℕ}
    (h : HasNumerator H (denominator w)) (hw : ∀ i, w i ≠ 0) :
    ∃ f : Polynomial ℤ, H = (f : PowerSeries ℤ) *
      PowerSeries.invOfUnit (denominator w : PowerSeries ℤ) 1 := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f, ?_⟩
  calc
    H = H * ((denominator w : PowerSeries ℤ) *
        PowerSeries.invOfUnit (denominator w : PowerSeries ℤ) 1) := by
      rw [PowerSeries.mul_invOfUnit _ _ (denominator_constantCoeff w hw), mul_one]
    _ = (f : PowerSeries ℤ) *
        PowerSeries.invOfUnit (denominator w : PowerSeries ℤ) 1 := by rw [← mul_assoc, hf]

/-- The standard-degree denominator is `(1-X)^m`. -/
theorem denominator_one (m : ℕ) : denominator (fun _ : Fin m => 1) = (1 - Polynomial.X) ^ m := by
  simp [denominator]

/-- Transport the standard Hilbert--Serre identity to rational coefficients. -/
theorem HasNumerator.standard_rational {H : PowerSeries ℤ} {m : ℕ}
    (h : HasNumerator H ((1 - Polynomial.X) ^ m)) :
    ∃ f : Polynomial ℤ,
      PowerSeries.map (Int.castRingHom ℚ) H =
        (f.map (Int.castRingHom ℚ) : PowerSeries ℚ) *
          (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ) := by
  obtain ⟨f, hf⟩ := h
  have he : PowerSeries.map (Int.castRingHom ℚ) H *
      (1 - PowerSeries.X) ^ m = (f.map (Int.castRingHom ℚ) : PowerSeries ℚ) := by
    simpa using congrArg (PowerSeries.map (Int.castRingHom ℚ)) hf
  refine ⟨f, ?_⟩
  calc
    PowerSeries.map (Int.castRingHom ℚ) H =
        PowerSeries.map (Int.castRingHom ℚ) H * ((1 - PowerSeries.X) ^ m *
          (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ)) := by
      rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, Units.inv_val, mul_one]
    _ = (f.map (Int.castRingHom ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ) := by rw [← mul_assoc, he]

end ANNS.Hilbert

namespace ANNS.ChapterI

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] [IsNoetherianRing A]

/-- I.5.16, with the specified positive-degree homogeneous algebra generators.
Finite-dimensionality is derived, and the numerator belongs to `ℤ[X]`. -/
theorem theorem_5_16 (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    {m : ℕ} (x : Fin m → A) (w : Fin m → ℕ)
    (hw : ∀ i, w i ≠ 0) (hx : ∀ i, x i ∈ 𝒜 (w i))
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ f : Polynomial ℤ, Hilbert.dimensionSeries (fun n => Module.finrank K (𝒜 n)) =
      (f : PowerSeries ℤ) * PowerSeries.invOfUnit
        (Hilbert.denominator w : PowerSeries ℤ) 1 := by
  let : ∀ n, Module.Finite K (𝒜 n) := Hilbert.component_finite 𝒜 w x hx hw hgen
  exact (Hilbert.algebra_hasNumerator 𝒜 x w hx hgen).rational hw

/-- The standard-degree specialization of I.5.16, in the form used by I.5.17. -/
theorem theorem_5_16_standard (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    {m : ℕ} (x : Fin m → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ f : Polynomial ℤ,
      PowerSeries.map (Int.castRingHom ℚ)
        (Hilbert.dimensionSeries (fun n => Module.finrank K (𝒜 n))) =
      (f.map (Int.castRingHom ℚ) : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ) := by
  let : ∀ n, Module.Finite K (𝒜 n) := Hilbert.component_finite 𝒜 (fun _ => 1) x hx
    (fun _ => one_ne_zero) hgen
  have h := Hilbert.algebra_hasNumerator 𝒜 x (fun _ => 1) hx hgen
  change Hilbert.HasNumerator _ (Hilbert.denominator (fun _ : Fin m => 1)) at h
  rw [Hilbert.denominator_one] at h
  exact h.standard_rational

end ANNS.ChapterI
