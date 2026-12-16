module

public import ANNS.ChapterIII.WeierstrassQuotient
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! # ANNS III.1.33. Comparing analytic and polynomial factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace ANNS.ChapterIII.Weierstrass
open Filter Polynomial
open scoped Topology Classical
open Oka (HolGerm germAt)
open Oka.HolGerm
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {N : ℕ} {P Q : Polynomial (HolGerm V)} {f g : HolGerm (V × ℂ)}

/-- A divisor of a distinguished polynomial is an analytic unit exactly when
it was already a polynomial unit. This fails for arbitrary polynomials. -/
theorem Distinguished.unit_iff_of_dvd (h : Distinguished P N) (hd : Q ∣ P) :
    IsUnit (polynomial Q) ↔ IsUnit Q := by
  refine ⟨fun hu ↦ ?_,fun hu ↦ hu.map polynomial⟩
  apply isUnit_of_isUnit_leadingCoeff_of_isUnit_map value (h.monic.isUnit_leadingCoeff_of_dvd hd)
  have hQ : ¬ X ∣ Q.map value := by
    rw [X_dvd_iff,coeff_map,← value_polynomial]
    exact (isUnit_iff_value_ne_zero _).mp hu
  have hc : IsCoprime X (Q.map value) := prime_X.irreducible.coprime_iff_not_dvd.mpr hQ
  apply (hc.symm.pow_right (n := N)).isUnit_of_dvd
  rw [← h.2.2]
  exact Polynomial.map_dvd _ hd

theorem Distinguished.irreducible_of_analytic (h : Distinguished P N)
    (hi : Irreducible (polynomial P)) : Irreducible P := by
  refine ⟨fun hu ↦ hi.not_isUnit (hu.map polynomial),?_⟩
  intro Q R e
  have hq : Q ∣ P := ⟨R,e⟩
  have hr : R ∣ P := ⟨Q,e.trans (mul_comm _ _)⟩
  rw [← h.unit_iff_of_dvd hq,← h.unit_iff_of_dvd hr]
  exact hi.isUnit_or_isUnit ((congrArg polynomial e).trans (map_mul polynomial Q R))

variable [FiniteDimensional ℂ V]

/-- Transport primality through the quotient algebra isomorphism of III.1.31. -/
theorem Distinguished.prime_iff (h : Distinguished P N) : Prime (polynomial P) ↔ Prime P := by
  rw [← Ideal.span_singleton_prime h.ne_zero,← Ideal.span_singleton_prime h.monic.ne_zero,
    ← Ideal.Quotient.isDomain_iff_prime,← Ideal.Quotient.isDomain_iff_prime]
  let e := proposition_1_31_algebra h
  exact ⟨fun _ ↦ Function.Injective.isDomain e e.injective,
    fun _ ↦ Function.Injective.isDomain e.symm e.symm.injective⟩

theorem Distinguished.irreducible_iff [UniqueFactorizationMonoid (HolGerm V)]
    (h : Distinguished P N) : Irreducible (polynomial P) ↔ Irreducible P :=
  ⟨h.irreducible_of_analytic,fun hi ↦ (h.prime_iff.mpr hi.prime).irreducible⟩

end ANNS.ChapterIII.Weierstrass
