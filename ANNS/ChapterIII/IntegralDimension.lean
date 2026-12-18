module

public import ANNS.ChapterIII.HolomorphicDimension
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Oka.FiniteAlgebra

/-! # ANNS III.2.43. Krull dimension of a germ finite and dominant over the base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

set_option synthInstance.maxHeartbeats 240000
namespace ANNS.ChapterIII.Parametrization
open Filter Set
open scoped Topology Classical
open Oka Oka.Second Oka.FiniteMap Oka.HolGerm Oka.Weak Oka.Third

variable {V B : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    {Z T : Set V} {π : V → B} {a : V} {t : V → ℂ}
    {n m k : ℕ} {c : Fin (k+1) → B → ℂ} {d : B → ℂ} {J : B × ℂ → V}

theorem finite_dimension {R S : Type} [CommRing R] [CommRing S] (r : R →+* S)
    (hi : Function.Injective r) (hf : letI := r.toAlgebra; Module.Finite R S) :
    ringKrullDim S = ringKrullDim R := by
  let := r.toAlgebra
  have : Module.Finite R S := hf
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.of_finite R S
  apply le_antisymm
  · apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S))
    intro p q hp
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := p.asIdeal) (J := q.asIdeal) hp
  refine iSup_le fun l ↦ ?_
  have hin : Function.Injective (algebraMap R S) := hi
  obtain ⟨Q,_,hQ,hq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S)
    (by simp [Ideal.comap_bot_of_injective (algebraMap R S) hin])
  have : Q.LiesOver l.head.asIdeal := ⟨hq.symm⟩
  obtain ⟨L,he,_⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
  exact le_sSup ⟨L,by dsimp only; rw [he]⟩

open ComplexGeometry.AnalyticGeometry.Dimension (hol_dimension)

theorem dominant_dimension [FiniteDimensional ℂ V] {σ : V → Space m} (h : Dominant σ Z a) :
    ringKrullDim (Oka.Third.LocalRing Z a) = m :=
  (finite_dimension h.induced h.injective h.module_finite).trans (hol_dimension m)

theorem dimension_of_germ (he : ∀ᶠ z in 𝓝 a, z ∈ Z ↔ z ∈ T) :
    ringKrullDim (Oka.Third.LocalRing Z a) = ringKrullDim (Oka.Third.LocalRing T a) := by
  unfold Oka.Third.LocalRing
  rw [ideal_eq he]

end ANNS.ChapterIII.Parametrization
