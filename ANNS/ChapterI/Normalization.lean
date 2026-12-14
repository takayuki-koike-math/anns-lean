module

public import Mathlib.RingTheory.NoetherNormalization
public import ANNS.ChapterI.NormalizationDimension

/-! # ANNS I.5.10: linear Noether normalization

The normalization parameters are linear combinations of the specified algebra
generators, are algebraically independent, and have the prescribed transcendence
degree. The proof works over any infinite field, including the complex numbers.
No additional mathematical input is assumed.
-/

@[expose] public noncomputable section

namespace ANNS.ChapterI

/-- ANNS I.5.10, over any infinite field. The polynomial map is injective by
algebraic independence and integral; thus its image is the required polynomial
subalgebra. The conclusion also covers transcendence degree zero. -/
theorem theorem_5_10 (K R : Type*) [Field K] [Infinite K] [CommRing R]
    [IsDomain R] [Algebra K R] (n d : ℕ) (x : Fin n → R)
    (hx : Algebra.adjoin K (Set.range x) = ⊤)
    (hd : Algebra.trdeg K (FractionRing R) = d) :
    ∃ c : Fin d → Fin n → K,
      AlgebraicIndependent K (fun i => ∑ j, c i j • x j) ∧
      (MvPolynomial.aeval (R := K) (fun i => ∑ j, c i j • x j)).IsIntegral := by
  obtain ⟨d', _, c, hi, hg, ht⟩ :=
    ANNS.LinearNormalization.normalization_coefficients n x hx
  have he : d' = d := by exact_mod_cast ht.symm.trans hd
  subst d'
  exact ⟨c, hi, hg⟩

/-- General Noether normalization, the proved core of I.5.10. -/
theorem theorem_5_10_integral (K R : Type*) [Field K] [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.FiniteType K R] :
    ∃ d, ∃ f : MvPolynomial (Fin d) K →ₐ[K] R, Function.Injective f ∧ f.IsIntegral :=
  exists_integral_inj_algHom_of_fg K R

/-- The normalization can be chosen module-finite. This does not assert linearity
with respect to a prescribed family of algebra generators. -/
theorem theorem_5_10_finite (K R : Type*) [Field K] [CommRing R] [Nontrivial R]
    [Algebra K R] [Algebra.FiniteType K R] :
    ∃ d, ∃ f : MvPolynomial (Fin d) K →ₐ[K] R, Function.Injective f ∧ f.Finite :=
  exists_finite_inj_algHom_of_fg K R

end ANNS.ChapterI
