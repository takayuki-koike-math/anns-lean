module

public import ANNS.ChapterI.ReesModules
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # The associated graded ring and its successive-quotient decomposition

The ring operations come from the quotient Rees algebra. The explicit linear
equivalence with `⨁ n, I^n / I^(n+1)` identifies its homogeneous pieces.
-/

@[expose] public noncomputable section

namespace ANNS.AssociatedGraded

open scoped DirectSum

variable {R : Type*} [CommRing R]

/-- The degree `n` piece, with the standard `R/I`-module structure. -/
abbrev Piece (I : Ideal R) (n : ℕ) :=
  (I ^ n : Ideal R) ⧸ (I • ⊤ : Submodule R (I ^ n : Ideal R))

theorem piece_relation (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    x ∈ (I • ⊤ : Submodule R (I ^ n : Ideal R)) ↔ (x : R) ∈ I ^ (n + 1) := by
  simp [Submodule.mem_smul_top_iff, pow_succ']

/-- The finite family of coefficient classes of a Rees polynomial. -/
def coefficients (I : Ideal R) : reesAlgebra I →ₗ[R] ⨁ n, Piece I n where
  toFun p :=
    ⟨fun n => Submodule.Quotient.mk ⟨p.val.coeff n, p.property n⟩,
      Trunc.mk ⟨p.val.support.val, fun n => by
        by_cases h : n ∈ p.val.support
        · exact Or.inl h
        · right
          have he : (⟨p.val.coeff n, p.property n⟩ : ↥(I ^ n)) = 0 :=
            Subtype.ext (Polynomial.notMem_support_iff.mp h)
          rw [he, Submodule.Quotient.mk_zero]⟩⟩
  map_add' p q := by
    ext n
    exact congrArg Submodule.Quotient.mk
      (show (⟨(p + q).val.coeff n, (p + q).property n⟩ : ↥(I ^ n)) =
        ⟨p.val.coeff n, p.property n⟩ + ⟨q.val.coeff n, q.property n⟩ from
          Subtype.ext (Polynomial.coeff_add _ _ _))
  map_smul' r p := by
    ext n
    exact congrArg Submodule.Quotient.mk
      (show (⟨(r • p).val.coeff n, (r • p).property n⟩ : ↥(I ^ n)) =
        r • ⟨p.val.coeff n, p.property n⟩ from Subtype.ext (AddMonoidAlgebra.coeff_smul_apply _ _ _))

theorem coefficients_apply (I : Ideal R) (p : reesAlgebra I) (n : ℕ) :
    coefficients I p n = Submodule.Quotient.mk ⟨p.val.coeff n, p.property n⟩ := rfl

theorem coefficients_homogeneous (I : Ideal R) (n : ℕ) (x : ↥(I ^ n)) :
    coefficients I (ANNS.Rees.homogeneous I n x) =
      DirectSum.of (Piece I) n (Submodule.Quotient.mk x) := by
  ext j
  by_cases h : n = j
  · subst j
    simp [coefficients_apply, ANNS.Rees.homogeneous]
  · rw [DirectSum.of_eq_of_ne n j _ (Ne.symm h), coefficients_apply]
    have he : (⟨(ANNS.Rees.homogeneous I n x).val.coeff j,
        (ANNS.Rees.homogeneous I n x).property j⟩ : ↥(I ^ j)) = 0 := by
      apply Subtype.ext
      simp [ANNS.Rees.homogeneous, Polynomial.coeff_monomial, h]
    rw [he, Submodule.Quotient.mk_zero]

theorem coefficients_surjective (I : Ideal R) : Function.Surjective (coefficients I) := by
  intro x
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy =>
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact ⟨p + q, map_add _ _ _⟩
  | of n x =>
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact ⟨ANNS.Rees.homogeneous I n x, coefficients_homogeneous I n x⟩

theorem coefficients_ker (I : Ideal R) :
    (coefficients I).ker = (I.map (algebraMap R (reesAlgebra I))).restrictScalars R := by
  ext p
  rw [LinearMap.mem_ker, DFinsupp.ext_iff, Submodule.restrictScalars_mem,
    ANNS.Rees.gradedQuotient_relation]
  simp only [coefficients_apply, DFinsupp.zero_apply, Submodule.Quotient.mk_eq_zero,
    piece_relation]

/-- The quotient-Rees ring is exactly the direct sum in ANNS I.5.13. -/
def ringEquivDirectSum (I : Ideal R) :
    ANNS.Rees.gradedQuotient I ≃ₗ[R] ⨁ n, Piece I n := by
  let J := I.map (algebraMap R (reesAlgebra I))
  let e₁ : ANNS.Rees.gradedQuotient I ≃ₗ[R] ↥(reesAlgebra I) ⧸ (J.restrictScalars R) :=
    (Submodule.Quotient.restrictScalarsEquiv R J).symm
  let e₂ : (↥(reesAlgebra I) ⧸ (J.restrictScalars R)) ≃ₗ[R]
      ↥(reesAlgebra I) ⧸ (coefficients I).ker :=
    Submodule.quotEquivOfEq _ _ (coefficients_ker I).symm
  let e₃ := LinearMap.quotKerEquivOfSurjective (R := R)
    (M := ↥(reesAlgebra I)) (M₂ := DirectSum ℕ (Piece I))
    (coefficients I) (coefficients_surjective I)
  exact e₁.trans (e₂.trans e₃)

theorem ringEquivDirectSum_mk (I : Ideal R) (p : reesAlgebra I) :
    ringEquivDirectSum I (Ideal.Quotient.mk _ p) = coefficients I p := rfl

end ANNS.AssociatedGraded
