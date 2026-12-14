module

public import ANNS.ChapterI.LinearCoordinateChange
public import Mathlib.RingTheory.NoetherNormalization

/-! # Eliminating one generator by an integral polynomial relation

This is the quotient construction in mathlib's Noether-normalization argument,
parameterized by a coordinate equivalence so that linear substitutions can be used.
-/

@[expose] public noncomputable section

namespace ANNS.LinearNormalization

open MvPolynomial Ideal Polynomial

variable {K : Type*} [Field K] {n : ℕ}
variable (e : MvPolynomial (Fin (n + 1)) K ≃ₐ[K] MvPolynomial (Fin (n + 1)) K)
variable (I : Ideal (MvPolynomial (Fin (n + 1)) K))

/-- Combined coordinate change and separation of the first variable. -/
abbrev separatedEquiv : MvPolynomial (Fin (n + 1)) K ≃ₐ[K]
    Polynomial (MvPolynomial (Fin n) K) := e.trans (MvPolynomial.finSuccEquiv K n)

/-- Return from the transformed quotient to the original quotient. -/
abbrev separatedQuotientEquiv :
    (Polynomial (MvPolynomial (Fin n) K) ⧸ I.map (separatedEquiv e).toRingHom) ≃ₐ[K]
      MvPolynomial (Fin (n + 1)) K ⧸ I :=
  Ideal.quotientEquivAlg _ _ (separatedEquiv e).symm (by
    exact (Ideal.map_of_equiv (I := I) (separatedEquiv e).toRingEquiv).symm)

/-- The inclusion of the remaining polynomial variables into the transformed quotient. -/
abbrev eliminationCore : MvPolynomial (Fin n) K →ₐ[MvPolynomial (Fin n) K]
    Polynomial (MvPolynomial (Fin n) K) ⧸ I.map (separatedEquiv e).toRingHom :=
  (Ideal.Quotient.mkₐ _ _).comp (Algebra.ofId _ _)

/-- Elimination map into the original quotient. -/
def elimination : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin (n + 1)) K ⧸ I :=
  (separatedQuotientEquiv e I).toAlgHom.comp ((eliminationCore e I).restrictScalars K)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- A relation whose transformed leading coefficient is a unit makes elimination integral. -/
theorem elimination_isIntegral (f : MvPolynomial (Fin (n + 1)) K) (hf : f ∈ I)
    (hu : IsUnit (separatedEquiv e f).leadingCoeff) : (elimination e I).IsIntegral := by
  have hcore : (eliminationCore e I).IsIntegral :=
    (Polynomial.monic_of_isUnit_leadingCoeff_inv_smul hu).quotient_isIntegral
      (Submodule.smul_of_tower_mem _ hu.unit⁻¹.val (Ideal.mem_map_of_mem _ hf))
  intro x
  obtain ⟨y, rfl⟩ := (separatedQuotientEquiv e I).surjective x
  obtain ⟨p, hp, hz⟩ := hcore y
  refine ⟨p, hp, ?_⟩
  change Polynomial.eval₂ (elimination e I).toRingHom (separatedQuotientEquiv e I y) p = 0
  change Polynomial.eval₂ (eliminationCore e I).toRingHom y p = 0 at hz
  change Polynomial.eval₂ ((separatedQuotientEquiv e I).toRingHom.comp
    (eliminationCore e I).toRingHom) ((separatedQuotientEquiv e I).toRingHom y) p = 0
  rw [← Polynomial.hom_eval₂, hz, map_zero]

/-- Formula for the remaining generators in the original quotient. -/
theorem elimination_X (i : Fin n) :
    elimination e I (MvPolynomial.X i) =
      Ideal.Quotient.mk I (e.symm (MvPolynomial.X i.succ)) := by
  change separatedQuotientEquiv e I
    (Ideal.Quotient.mk (I.map (separatedEquiv e).toRingHom) (Polynomial.C (MvPolynomial.X i))) = _
  rw [separatedQuotientEquiv, Ideal.quotientEquivAlg_mk]
  congr 1
  apply (separatedEquiv e).injective
  simp [separatedEquiv, MvPolynomial.finSuccEquiv_X_succ]

end ANNS.LinearNormalization
