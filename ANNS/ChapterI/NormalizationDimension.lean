module

public import ANNS.ChapterI.LinearNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! # The parameter count and prescribed generators in linear normalization -/

@[expose] public noncomputable section

namespace ANNS.LinearNormalization

open MvPolynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

/-- An integral injective polynomial presentation supplies a transcendence basis. -/
theorem normalization_transcendence_basis (d : ℕ)
    (g : MvPolynomial (Fin d) K →ₐ[K] R) (hg : Function.Injective g) (hi : g.IsIntegral) :
    IsTranscendenceBasis K (fun i => g (X i)) := by
  let : Algebra (MvPolynomial (Fin d) K) R := g.toAlgebra
  have : IsScalarTower K (MvPolynomial (Fin d) K) R :=
    IsScalarTower.of_algebraMap_eq (fun c => (g.commutes c).symm)
  have : FaithfulSMul (MvPolynomial (Fin d) K) R :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hg
  have : Algebra.IsIntegral (MvPolynomial (Fin d) K) R := ⟨hi⟩
  exact (IsTranscendenceBasis.mvPolynomial (Fin d) K).algebraMap_comp

variable [IsDomain R]

/-- The number of normalization parameters is the transcendence degree of the fraction field. -/
theorem normalization_trdeg (d : ℕ) (g : MvPolynomial (Fin d) K →ₐ[K] R)
    (hg : Function.Injective g) (hi : g.IsIntegral) :
    Algebra.trdeg K (FractionRing R) = d := by
  have : Algebra.IsAlgebraic R (FractionRing R) :=
    IsLocalization.isAlgebraic (FractionRing R) (nonZeroDivisors R)
  have hb := (normalization_transcendence_basis d g hg hi).algebraMap_comp
    (A := FractionRing R)
  have hcard := hb.lift_cardinalMk_eq_trdeg
  simpa using hcard.symm

variable [Infinite K]

/-- The normalization parameters can be written explicitly as linear combinations
of any specified algebra-generating family. -/
theorem normalization_coefficients (n : ℕ) (x : Fin n → R)
    (hx : Algebra.adjoin K (Set.range x) = ⊤) :
    ∃ d ≤ n, ∃ c : Fin d → Fin n → K,
      AlgebraicIndependent K (fun i => ∑ j, c i j • x j) ∧
      (MvPolynomial.aeval (R := K) (fun i => ∑ j, c i j • x j)).IsIntegral ∧
      Algebra.trdeg K (FractionRing R) = d := by
  have hq : Function.Surjective (MvPolynomial.aeval (R := K) x) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, hx]
  obtain ⟨d, hd, g, hg, hi, hs⟩ := normalization_of_surjective n (MvPolynomial.aeval x) hq
  have hs' : ∀ i, ∃ c : Fin n → K, ∑ j, c j • x j = g (X i) := by
    intro i
    apply (Submodule.mem_span_range_iff_exists_fun K).mp
    simpa using hs i
  choose c hc using hs'
  have he : MvPolynomial.aeval (fun i => ∑ j, c i j • x j) = g := by
    ext i
    simpa using hc i
  refine ⟨d, hd, c, ?_, he ▸ hi, normalization_trdeg d g hg hi⟩
  rw [algebraicIndependent_iff_injective_aeval, he]
  exact hg

end ANNS.LinearNormalization
