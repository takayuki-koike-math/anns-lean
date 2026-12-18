module

public import Oka.HilbertSamuelPositive
public import Mathlib.RingTheory.KrullDimension.Module

/-! Strict decrease along chains of primes by multiplication in a domain and the shifted lower bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000
variable {R V W U T : Type} [CommRing R] [Module ℂ R]
variable [AddCommGroup V] [Module R V] [Module ℂ V] [IsScalarTower ℂ R V]
variable [AddCommGroup W] [Module R W] [Module ℂ W] [IsScalarTower ℂ R W]
variable [AddCommGroup U] [Module R U] [Module ℂ U] [IsScalarTower ℂ R U]
variable [AddCommGroup T] [Module R T] [Module ℂ T] [IsScalarTower ℂ R T]
variable {I J : Ideal R} {d k n : ℕ}
variable [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R V]
variable [IsScalarTower ℂ R R] {p q : Ideal R}

omit [Module ℂ R] [IsScalarTower ℂ R R] [IsNoetherianRing R] [IsLocalRing R] in
theorem prime_maps [p.IsPrime] (a : p < q) :
    ∃ u : (R ⧸ p) →ₗ[R] (R ⧸ p), Function.Injective u ∧ ∀ x, Submodule.factor a.le (u x) = 0 := by
  obtain ⟨t,b,c⟩ := Set.not_subset.mp (show ¬ (q : Set R) ⊆ p from a.not_ge)
  refine ⟨LinearMap.lsmul R (R ⧸ p) t,?_,?_⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := p.mkQ_surjective x
    have h : t*y ∈ p := (Ideal.Quotient.eq_zero_iff_mem (I := p)).mp hx
    exact (Ideal.Quotient.eq_zero_iff_mem (I := p)).mpr
      ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left c)
  intro x
  obtain ⟨y,rfl⟩ := p.mkQ_surjective x
  exact (Ideal.Quotient.eq_zero_iff_mem (I := q)).mpr (q.mul_mem_right y b)

theorem prime_degree [p.IsPrime] [q.IsPrime] (h : FiniteBlocks I R) (e : I ≠ ⊤)
    (a : p < q) :
    (poly (numbers I (R ⧸ q))).natDegree < (poly (numbers I (R ⧸ p))).natDegree := by
  obtain ⟨u,l,z⟩ := prime_maps a
  exact quotient_degree_drop (h.quotient p.mkQ_surjective) l z
    (Submodule.factor_surjective a.le) (poly_nonzero (h.quotient q.mkQ_surjective) e)

omit [IsLocalRing R] in
theorem degree_at_prime (h : FiniteBlocks I R) (t : FiniteBlocks I V)
    {P : PrimeSpectrum R} (a : P ∈ Module.support R V) :
    (poly (numbers I (R ⧸ P.asIdeal))).natDegree ≤ (poly (numbers I V)).natDegree := by
  obtain ⟨v,l⟩ := Module.mem_support_iff_exists_annihilator.mp a
  rw [Submodule.annihilator_span_singleton] at l
  exact subquotient_degree t (h.quotient P.asIdeal.mkQ_surjective)
    (LinearMap.toSpanSingleton R V v) (by rwa [Submodule.ker_mkQ]) P.asIdeal.mkQ_surjective
end Oka.Grauert.HilbertSamuel
