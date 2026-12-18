module

public import Oka.NormalizeBaseStalk
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors

/-! Integral extensions preserve coheight on spectra and injective integral maps preserve Krull dimension. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {R S : Type*} [CommRing R] [CommRing S]

open scoped ENat

theorem strict_comap [Algebra R S] [Algebra.IsIntegral R S] :
    StrictMono (PrimeSpectrum.comap (algebraMap R S)) := by
  intro P Q h
  have l : P.asIdeal < Q.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h
  obtain ⟨x,t,u⟩ := Set.not_subset.mp (show ¬(Q.asIdeal : Set S) ⊆ P.asIdeal from l.not_ge)
  exact (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp
    (Ideal.under_lt_under_of_integral_mem_sdiff l.le ⟨t,u⟩ (Algebra.IsIntegral.isIntegral (R := R) x))

theorem integral_coheight (R : Type*) [CommRing R] [Algebra R S] [Algebra.IsIntegral R S]
    (P : PrimeSpectrum S) :
    Order.coheight P = Order.coheight (PrimeSpectrum.comap (algebraMap R S) P) := by
  refine Order.coheight_eq_of_strictMono _ strict_comap ?_ P
  intro p q h
  have u : p.asIdeal.under R < q.asIdeal := (PrimeSpectrum.asIdeal_lt_asIdeal _ _).mpr h
  obtain ⟨Q,k,a,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal p.asIdeal u.le
  refine ⟨⟨Q,a⟩,(PrimeSpectrum.asIdeal_lt_asIdeal _ _).mp (lt_of_le_of_ne k ?_),
    PrimeSpectrum.ext e⟩
  intro d
  exact u.ne ((congrArg (Ideal.under R) d).trans e)

theorem integral_dimension [Algebra R S] [Algebra.IsIntegral R S]
    (h : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  refine le_antisymm (Order.krullDim_le_of_strictMono _ strict_comap) ?_
  unfold ringKrullDim
  rw [Order.krullDim_eq_iSup_coheight]
  refine iSup_le fun p => ?_
  have t : (⊥ : Ideal S).under R = ⊥ := (RingHom.injective_iff_ker_eq_bot _).mp h
  obtain ⟨Q,_,a,e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal (⊥ : Ideal S)
    (t.le.trans bot_le)
  let q : PrimeSpectrum S := ⟨Q,a⟩
  have u : PrimeSpectrum.comap (algebraMap R S) q = p := PrimeSpectrum.ext e
  rw [← u,← integral_coheight]
  exact Order.coheight_le_krullDim _

theorem finite_dimension (f : R →+* S) (i : Function.Injective f)
    (h : letI := f.toAlgebra; Module.Finite R S) :
    ringKrullDim S = ringKrullDim R := by
  let _ := f.toAlgebra
  exact integral_dimension i

theorem finite_value (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    ∃ d : ℕ, ringKrullDim R = d := by
  exact ⟨_,Order.krullDim_eq_length_of_finiteDimensionalOrder⟩
end Oka.Grauert.AnalyticDimension
