module

public import ANNS.ChapterIII.PolynomialFactors
public import ANNS.ChapterIII.RegularCoordinates
public import Mathlib.RingTheory.Noetherian.Basic

/-! # ANNS III.1.32–33. Unique factorization in the ring of convergent germs -/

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

theorem unit_iff_ne_zero [Subsingleton V] {a : HolGerm V} : IsUnit a ↔ a ≠ 0 := by
  rw [isUnit_iff_value_ne_zero,← map_zero (value (V := V)),Ne,value_injective.eq_iff]

variable [FiniteDimensional ℂ V]

theorem theorem_1_32 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : IsNoetherianRing (HolGerm V) := noetherian V

theorem factor_associated (h : f ≠ 0) :
    ∃ (L : (V × ℂ) ≃L[ℂ] (V × ℂ)) (P : Polynomial (HolGerm V)) (N : ℕ),
      Distinguished P N ∧ Associated (linearEquiv L f) (polynomial P) := by
  obtain ⟨L,N,hL⟩ := lemma_1_30 h
  obtain ⟨⟨u,p⟩,⟨hu,hp,e⟩,_⟩ := theorem_1_29 hL
  exact ⟨L,p,N,hp,by rw [e];exact associated_unit_mul_left _ _ hu⟩

theorem prime_of_irreducible [UniqueFactorizationMonoid (HolGerm V)]
    (hi : Irreducible f) : Prime f := by
  obtain ⟨L,P,N,hP,ha⟩ := factor_associated hi.ne_zero
  have hi' := ha.irreducible_iff.mp ((MulEquiv.irreducible_iff (linearEquiv L)).mpr hi)
  have hp := hP.prime_iff.mpr (hP.irreducible_of_analytic hi').prime
  exact (MulEquiv.prime_iff (linearEquiv L)).mp (ha.prime_iff.mpr hp)

theorem ufd_step [UniqueFactorizationMonoid (HolGerm V)] :
    UniqueFactorizationMonoid (HolGerm (V × ℂ)) := by
  let := theorem_1_32 (V × ℂ)
  let := IsNoetherianRing.wfDvdMonoid (R := HolGerm (V × ℂ))
  exact UniqueFactorizationMonoid.mk ⟨prime_of_irreducible,Prime.irreducible⟩

/-- Induction on complex dimension. Noetherianity supplies termination of factorization.
The quotient comparison transfers primality to the ring of germs. -/
theorem theorem_1_33 (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] : UniqueFactorizationMonoid (HolGerm V) := by
  generalize hn : Module.finrank ℂ V = n
  induction n generalizing V with
  | zero =>
    let : Subsingleton V := Module.finrank_zero_iff.mp hn
    let := theorem_1_32 V
    let := IsNoetherianRing.wfDvdMonoid (R := HolGerm V)
    exact UniqueFactorizationMonoid.mk
      ⟨fun h ↦ (h.not_isUnit (unit_iff_ne_zero.mpr h.ne_zero)).elim,Prime.irreducible⟩
  | succ n ih =>
    let L : V ≃L[ℂ] ((Fin n → ℂ) × ℂ) :=
      ContinuousLinearEquiv.ofFinrankEq (by simp [hn,Module.finrank_prod])
    let := ih (Fin n → ℂ) (by simp)
    exact (linearEquiv L).toMulEquiv.uniqueFactorizationMonoid ufd_step

theorem irreducible_polynomial_iff (h : Distinguished P N) :
    Irreducible (polynomial P) ↔ Irreducible P := by
  let := theorem_1_33 V
  exact h.irreducible_iff

end ANNS.ChapterIII.Weierstrass
