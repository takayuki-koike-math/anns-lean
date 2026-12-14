module

public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.Basic.Complex.Basic

/-! # ANNS I.5.11: the power-series completion

We represent a polynomial ring in one variable by `MvPolynomial PUnit R`.
`polynomialPresentation` identifies it with `Polynomial R`, and
`polynomialPresentation_ideal` identifies the variable ideal with `(X)`.
`PowerSeries R` is definitionally `MvPowerSeries PUnit R`.
Thus the computed completion is the ring in the exercise, in an explicitly
identified one-variable presentation. The truncation formula implements the
Appendix solution (printed p. 817).
-/

@[expose] public noncomputable section

namespace ANNS.PowerSeriesCompletion

variable (R : Type*) [CommRing R]

/-- Identification of the chosen one-variable polynomial presentation. -/
def polynomialPresentation : MvPolynomial PUnit R ≃ₐ[R] Polynomial R :=
  MvPolynomial.uniqueAlgEquiv R PUnit

/-- The variable ideal in that presentation is precisely `(X)`. -/
theorem polynomialPresentation_ideal :
    (MvPolynomial.idealOfVars PUnit R).map (polynomialPresentation R).toRingHom =
      Ideal.span {(Polynomial.X : Polynomial R)} := by
  rw [MvPolynomial.idealOfVars, Ideal.map_span]
  congr 1
  ext p
  simp [polynomialPresentation, Set.mem_range, Set.mem_image, eq_comm]

/-- Completion in finitely many variables; also the completion assertion in I.5.18. -/
def multivariate (σ : Type*) [Finite σ] :
    AdicCompletion (MvPolynomial.idealOfVars σ R) (MvPolynomial σ R) ≃ₐ[R]
      MvPowerSeries σ R :=
  (MvPowerSeries.toAdicCompletionAlgEquiv σ R).symm.restrictScalars R

/-- The inverse sends a series to its compatible truncations. -/
theorem multivariate_symm_truncation (σ : Type*) [Finite σ]
    (p : MvPowerSeries σ R) (n : ℕ) :
    ((multivariate R σ).symm p).val n =
      Ideal.Quotient.mk (MvPolynomial.idealOfVars σ R ^ n • ⊤) (p.truncTotal n) := rfl

/-- The completion equivalence respects the natural polynomial embedding. -/
theorem multivariate_of (σ : Type*) [Finite σ] (p : MvPolynomial σ R) :
    multivariate R σ (AdicCompletion.of (MvPolynomial.idealOfVars σ R) _ p) =
      p.toMvPowerSeries := by
  change (MvPowerSeries.toAdicCompletionAlgEquiv σ R).symm
    (AdicCompletion.of (MvPolynomial.idealOfVars σ R) _ p) = p.toMvPowerSeries
  apply (MvPowerSeries.toAdicCompletionAlgEquiv σ R).symm_apply_eq.mpr
  exact (MvPowerSeries.toAdicCompletion_coe p).symm

end ANNS.PowerSeriesCompletion

namespace ANNS.ChapterI

/-- ANNS Mini-Exercise I.5.11, in the one-variable presentation documented above. -/
def miniExercise_5_11 :
    AdicCompletion (MvPolynomial.idealOfVars PUnit ℂ) (MvPolynomial PUnit ℂ) ≃ₐ[ℂ]
      PowerSeries ℂ :=
  ANNS.PowerSeriesCompletion.multivariate ℂ PUnit

end ANNS.ChapterI
