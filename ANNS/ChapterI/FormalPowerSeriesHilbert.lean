module

public import ANNS.ChapterI.FormalPowerSeriesGraded
public import ANNS.ChapterI.HilbertSeries
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.Sym.NatCard
public import Mathlib.Algebra.Polynomial.RingDivision

/-! # The explicit Hilbert series in ANNS I.5.18

The coefficients are the dimensions of the actual ideal-power quotients.
Counting exponent vectors uses mathlib's symmetric-power counting theorem.
-/

@[expose] public noncomputable section

namespace ANNS.FormalPowerSeries

/-- Fixed-degree exponent vectors are multisets of variables of that cardinality. -/
def monomialsEquivSym (σ : Type*) (r : ℕ) : Monomials σ r ≃ Sym σ r := by
  classical
  exact (Sym.equivNatSum σ r).symm

/-- Stars and bars, in the order of the binomial coefficients used by ANNS. -/
theorem monomials_card (n r : ℕ) (hn : 0 < n) :
    Nat.card (Monomials (Fin n) r) = (r + n - 1).choose (n - 1) := by
  rw [Nat.card_congr (monomialsEquivSym (Fin n) r), Sym.natCard_sym_eq_choose]
  simp only [Nat.card_fin]
  rw [← Nat.choose_symm (show r ≤ n + r - 1 by omega)]
  congr 1 <;> omega

/-- The dimension is the number of monomials, with no unproved basis hypothesis. -/
theorem piece_finrank (σ K : Type*) [Finite σ] [Field K] (r : ℕ) :
    Module.finrank K (AssociatedGraded.Piece (variablesIdeal σ K) r) =
      Nat.card (Monomials σ r) := by
  let : Fintype (Monomials σ r) := Fintype.ofFinite _
  simpa only [Nat.card_eq_fintype_card] using Module.finrank_eq_card_basis (monomialBasis σ K r)

/-- Every associated graded piece is finite-dimensional. -/
theorem piece_finite (σ K : Type*) [Finite σ] [Field K] (r : ℕ) :
    Module.Finite K (AssociatedGraded.Piece (variablesIdeal σ K) r) :=
  Module.Finite.of_basis (monomialBasis σ K r)

/-- The binomial dimension formula for a positive number of variables. -/
theorem piece_finrank_choose (K : Type*) [Field K] (n r : ℕ) (hn : 0 < n) :
    Module.finrank K (AssociatedGraded.Piece (variablesIdeal (Fin n) K) r) =
      (r + n - 1).choose (n - 1) := by
  rw [piece_finrank, monomials_card n r hn]

/-- The actual Hilbert series of the associated graded power-series ring. -/
def gradedHilbertSeries (K : Type*) [Field K] (n : ℕ) : PowerSeries ℤ :=
  Hilbert.dimensionSeries (fun r =>
    Module.finrank K (AssociatedGraded.Piece (variablesIdeal (Fin n) K) r))

/-- I.5.18: the Hilbert series is exactly `1/(1-t)^n`. -/
theorem gradedHilbertSeries_eq (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    gradedHilbertSeries K n = (PowerSeries.invOneSubPow ℤ n : PowerSeries ℤ) := by
  ext r
  change PowerSeries.coeff r (Hilbert.dimensionSeries _) = _
  rw [Hilbert.dimensionSeries_coeff, piece_finrank_choose K n r hn,
    PowerSeries.invOneSubPow_val_eq_mk_sub_one_add_choose_of_pos ℤ n hn,
    PowerSeries.coeff_mk]
  congr 2
  omega

/-- The cleared denominator form, over the integers. -/
theorem gradedHilbertSeries_mul (K : Type*) [Field K] (n : ℕ) (hn : 0 < n) :
    gradedHilbertSeries K n * (1 - PowerSeries.X) ^ n = 1 := by
  rw [gradedHilbertSeries_eq K n hn, ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
  exact Units.val_inv _

/-- The denominator has a zero of exactly order `n` at one. Together with the
constant numerator one, this certifies the pole order in I.5.18. -/
theorem hilbert_denominator_multiplicity (n : ℕ) :
    Polynomial.rootMultiplicity (1 : ℚ) ((1 - Polynomial.X) ^ n) = n := by
  rw [show (1 - Polynomial.X : Polynomial ℚ) =
    Polynomial.C (-1) * (Polynomial.X - Polynomial.C 1) by simp,
    mul_pow, ← Polynomial.C_pow, Polynomial.rootMultiplicity_C_mul (by simp),
    Polynomial.rootMultiplicity_X_sub_C_pow]

end ANNS.FormalPowerSeries

namespace ANNS.ChapterI

/-- The dimension of each monomial piece in I.5.18. -/
theorem example_5_18_piece_dimension (n r : ℕ) (hn : 0 < n) :
    Module.finrank ℂ (AssociatedGraded.Piece (FormalPowerSeries.variablesIdeal (Fin n) ℂ) r) =
      (r + n - 1).choose (n - 1) :=
  FormalPowerSeries.piece_finrank_choose ℂ n r hn

/-- The Hilbert-series formula in I.5.18. -/
theorem example_5_18_hilbert_series (n : ℕ) (hn : 0 < n) :
    FormalPowerSeries.gradedHilbertSeries ℂ n = (PowerSeries.invOneSubPow ℤ n : PowerSeries ℤ) :=
  FormalPowerSeries.gradedHilbertSeries_eq ℂ n hn

/-- The pole-order certificate: exact denominator multiplicity and nonvanishing
numerator at one in the explicit formula `1/(1-t)^n`. -/
theorem example_5_18_pole_order (n : ℕ) :
    Polynomial.rootMultiplicity (1 : ℚ) ((1 - Polynomial.X) ^ n) = n ∧
      (1 : Polynomial ℚ).eval 1 ≠ 0 :=
  ⟨FormalPowerSeries.hilbert_denominator_multiplicity n, by simp⟩

end ANNS.ChapterI
