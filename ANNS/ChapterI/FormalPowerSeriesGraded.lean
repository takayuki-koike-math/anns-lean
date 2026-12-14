module

public import ANNS.ChapterI.FormalPowerSeriesFiltration
public import ANNS.ChapterI.AssociatedGradedRing
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Monomial bases for the associated graded pieces, ANNS I.5.18 -/

@[expose] public noncomputable section

namespace ANNS.FormalPowerSeries

variable (σ K : Type*) [Finite σ] [Field K]

/-- Exponent vectors of a fixed total degree. -/
abbrev Monomials (n : ℕ) := {a : σ →₀ ℕ // Finsupp.degree a = n}

instance monomialsFinite (n : ℕ) : Finite (Monomials σ n) :=
  (Finsupp.finite_of_degree_eq n).to_subtype

/-- Extract the coefficients of the leading homogeneous degree. -/
def leadingCoefficients (n : ℕ) :
    ↥(variablesIdeal σ K ^ n) →ₗ[K] (Monomials σ n → K) where
  toFun p a := MvPowerSeries.coeff a.val p.val
  map_add' p q := by ext a; exact map_add (MvPowerSeries.coeff a.val) p.val q.val
  map_smul' r p := by ext a; exact map_smul (MvPowerSeries.coeff a.val) r p.val

/-- A monomial of degree `n` belongs to the `n`th power of the variable ideal. -/
theorem monomial_mem_power (n : ℕ) (a : Monomials σ n) (c : K) :
    MvPowerSeries.monomial a.val c ∈ variablesIdeal σ K ^ n := by
  classical
  rw [mem_variablesIdeal_pow_iff]
  intro b hb
  rw [MvPowerSeries.coeff_monomial, ite_eq_right]
  intro h
  subst b
  have := a.property
  omega

/-- Every set of leading coefficients is represented by its homogeneous polynomial. -/
theorem leadingCoefficients_surjective (n : ℕ) :
    Function.Surjective (leadingCoefficients σ K n) := by
  classical
  let : Fintype (Monomials σ n) := Fintype.ofFinite _
  intro f
  let p := ∑ a : Monomials σ n, MvPowerSeries.monomial a.val (f a)
  have hp : p ∈ variablesIdeal σ K ^ n :=
    Submodule.sum_mem _ (fun a _ => monomial_mem_power σ K n a (f a))
  refine ⟨⟨p, hp⟩, ?_⟩
  funext a
  change MvPowerSeries.coeff a.val p = f a
  simp only [p, map_sum, MvPowerSeries.coeff_monomial]
  have he : ∀ b : Monomials σ n, (a.val = b.val) ↔ a = b :=
    fun _ => Subtype.val_injective.eq_iff
  simp only [he, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The kernel is exactly the next ideal power, expressed in the standard
quotient module used by `ANNS.AssociatedGraded.Piece`. -/
theorem leadingCoefficients_kernel (n : ℕ) :
    (leadingCoefficients σ K n).ker =
      ((variablesIdeal σ K • ⊤ : Submodule (MvPowerSeries σ K)
        ↥(variablesIdeal σ K ^ n))).restrictScalars K := by
  ext p
  rw [LinearMap.mem_ker, funext_iff]
  change (∀ a : Monomials σ n, MvPowerSeries.coeff a.val p.val = 0) ↔
    p ∈ (variablesIdeal σ K • ⊤ : Submodule (MvPowerSeries σ K) ↥(variablesIdeal σ K ^ n))
  rw [AssociatedGraded.piece_relation, mem_variablesIdeal_pow_iff]
  constructor
  · intro h a ha
    by_cases han : Finsupp.degree a < n
    · exact (mem_variablesIdeal_pow_iff σ K n p.val).mp p.property a han
    · exact h ⟨a, by omega⟩
  · intro h a
    exact h a.val (by rw [a.property]; omega)

/-- The associated graded piece is the vector space with coordinates indexed
by the monomials of the corresponding total degree. -/
def pieceEquivCoefficients (n : ℕ) :
    AssociatedGraded.Piece (variablesIdeal σ K) n ≃ₗ[K] (Monomials σ n → K) := by
  let N := (variablesIdeal σ K • ⊤ : Submodule (MvPowerSeries σ K) ↥(variablesIdeal σ K ^ n))
  exact (Submodule.Quotient.restrictScalarsEquiv K N).symm.trans
    ((Submodule.quotEquivOfEq (R := K) (M := ↥(variablesIdeal σ K ^ n)) _ _
      (leadingCoefficients_kernel σ K n).symm).trans
      (LinearMap.quotKerEquivOfSurjective (R := K) (M := ↥(variablesIdeal σ K ^ n))
        (M₂ := Monomials σ n → K) (leadingCoefficients σ K n)
        (leadingCoefficients_surjective σ K n)))

theorem pieceEquivCoefficients_mk (n : ℕ) (p : ↥(variablesIdeal σ K ^ n)) :
    pieceEquivCoefficients σ K n (Submodule.Quotient.mk p) = leadingCoefficients σ K n p := rfl

/-- The promised monomial basis. -/
def monomialBasis (n : ℕ) :
    Module.Basis (Monomials σ n) K (AssociatedGraded.Piece (variablesIdeal σ K) n) := by
  let : Fintype (Monomials σ n) := Fintype.ofFinite _
  exact (Pi.basisFun K (Monomials σ n)).map (pieceEquivCoefficients σ K n).symm

/-- The basis vector is exactly the residue class of the corresponding monomial. -/
theorem monomialBasis_apply (n : ℕ) (a : Monomials σ n) :
    monomialBasis σ K n a = Submodule.Quotient.mk
      (⟨MvPowerSeries.monomial a.val 1, monomial_mem_power σ K n a 1⟩ :
        ↥(variablesIdeal σ K ^ n)) := by
  classical
  apply (pieceEquivCoefficients σ K n).injective
  funext b
  simp [monomialBasis, pieceEquivCoefficients_mk, leadingCoefficients, Pi.single_apply,
    MvPowerSeries.coeff_monomial, Subtype.ext_iff, eq_comm]

end ANNS.FormalPowerSeries
