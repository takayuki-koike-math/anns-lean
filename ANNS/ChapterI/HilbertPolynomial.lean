module

public import ANNS.ChapterI.HilbertRational

/-! # The Hilbert polynomial, ANNS I.5.17

Existence, uniqueness and the degree bound for the actual homogeneous-component
dimensions follow from the proved Hilbert--Serre theorem. The formal-series
lemmas are also available independently.
-/

@[expose] public noncomputable section

namespace ANNS.ChapterI

/-- I.5.17's formal-series calculation, including the zero-variable case. -/
theorem corollary_5_17_series (f : Polynomial ℚ) (m : ℕ) :
    ∃! P : Polynomial ℚ, (P = 0 ∨ P.natDegree ≤ m - 1) ∧
      ∃ N : ℕ, ∀ n > N,
        PowerSeries.coeff n ((f : PowerSeries ℚ) *
          (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ)) =
          P.eval (n : ℚ) := by
  obtain ⟨P, hP, hUnique⟩ := Polynomial.existsUnique_hilbertPoly f m
  have hEq : P = Polynomial.hilbertPoly f m :=
    Polynomial.eq_hilbertPoly_of_forall_coeff_eq_eval hP.choose hP.choose_spec
  refine ⟨P, ⟨?_, hP⟩, fun Q hQ => hUnique Q hQ.2⟩
  by_cases h : P = 0
  · exact Or.inl h
  · right
    rw [hEq, Polynomial.natDegree_hilbertPoly_of_ne_zero (hEq ▸ h)]
    omega

/-- The conclusion for any given sequence of dimensions, once its series formula
has been proved. The formula is an explicit premise, not an accepted input. -/
theorem corollary_5_17_of_series (a : ℕ → ℕ) (f : Polynomial ℚ) (m : ℕ)
    (ha : ∀ n, (a n : ℚ) =
      PowerSeries.coeff n ((f : PowerSeries ℚ) *
        (PowerSeries.invOneSubPow ℚ m : PowerSeries ℚ))) :
    ∃! P : Polynomial ℚ, (P = 0 ∨ P.natDegree ≤ m - 1) ∧
      ∃ N : ℕ, ∀ n > N, (a n : ℚ) = P.eval (n : ℚ) := by
  simpa only [ha] using corollary_5_17_series f m

/-- I.5.17: the actual dimension sequence of a standard graded Noetherian algebra
has a unique eventual rational polynomial, with the stated degree bound.
The zero-generator case is included. -/
theorem corollary_5_17 {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [IsNoetherianRing A] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜]
    {m : ℕ} (x : Fin m → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (hgen : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃! P : Polynomial ℚ, (P = 0 ∨ P.natDegree ≤ m - 1) ∧
      ∃ N : ℕ, ∀ n > N, (Module.finrank K (𝒜 n) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨f, hf⟩ := theorem_5_16_standard 𝒜 x hx hgen
  apply corollary_5_17_of_series _ (f.map (Int.castRingHom ℚ)) m
  intro n
  have h := congrArg (PowerSeries.coeff n) hf
  simpa using h

end ANNS.ChapterI
