module

public import Oka.AnalyticPolynomial
public import Oka.Primitive
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Perfect

/-! Reduce a monic Weierstrass polynomial over the integrally closed base ring. -/

@[expose] public section
noncomputable section
open Set Filter Polynomial
open scoped Topology ContDiff Classical
namespace Oka.Cartan
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open HolGerm Second FiniteMap Third Weak
variable {R : Type} [CommRing R]


theorem squarefree_part [IsIntegrallyClosed R] (K : Type) [Field K] [Algebra R K]
    [IsFractionRing R K] [CharZero K] {P : R[X]} (hp : P.Monic) :
    ∃ (Q : R[X]) (n : ℕ), Q.Monic ∧ Q ∣ P ∧ P ∣ Q^n ∧
      (Q.map (algebraMap R K)).Separable := by
  let i := algebraMap R K
  obtain ⟨p,n,hf,hd,hpow⟩ := exists_squarefree_dvd_pow_of_ne_zero (hp.map i).ne_zero
  have hn : p ≠ 0 := ne_zero_of_dvd_ne_zero (hp.map i).ne_zero hd
  obtain ⟨Q,hQ⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd K hp hd
  have hu : IsUnit (C p.leadingCoeff) := (isUnit_iff_ne_zero.mpr
    (leadingCoeff_ne_zero.mpr hn)).map C
  have hqm : Q.Monic := by
    apply monic_of_injective (IsFractionRing.injective R K)
    have he := congrArg leadingCoeff hQ
    rw [leadingCoeff_mul,leadingCoeff_C] at he
    exact mul_right_cancel₀ (leadingCoeff_ne_zero.mpr hn) (he.trans (one_mul _).symm)
  have hq : Q.map i ∣ p := ⟨_,hQ.symm⟩
  refine ⟨Q,n,hqm,hp.dvd_of_fraction_map_dvd_fraction_map hqm (hq.trans hd),?_,
    PerfectField.separable_iff_squarefree.mpr (hf.squarefree_of_dvd hq)⟩
  apply (hqm.pow n).dvd_of_fraction_map_dvd_fraction_map (K := K) hp
  rw [Polynomial.map_pow]
  rw [← hQ,mul_pow] at hpow
  exact (hu.pow n).dvd_mul_right.mp hpow

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

theorem reduced_distinguished {P : (HolGerm V)[X]} (hp : P.Monic)
    (hc : P.map HolGerm.value = X ^ P.natDegree) :
    ∃ (Q : (HolGerm V)[X]) (n : ℕ), Q.Monic ∧ Q ∣ P ∧ P ∣ Q^n ∧
      Q.map HolGerm.value = X ^ Q.natDegree ∧
      resultant Q (derivative Q) Q.natDegree (Q.natDegree-1) ≠ 0 := by
  let := Third.integrally_closed V
  have : CharZero (HolGerm V) := by
    constructor
    intro m n h
    have h' := congrArg (HolGerm.value (V := V)) h
    simp only [map_natCast,Nat.cast_inj] at h'
    exact h'
  obtain ⟨Q,n,hm,hd,he,hs⟩ := squarefree_part (FractionRing (HolGerm V)) hp
  refine ⟨Q,n,hm,hd,he,?_,sep_resultant hm _ hs⟩
  have hq := Polynomial.map_dvd HolGerm.value hd
  rw [hc] at hq
  obtain ⟨j,_,hj⟩ := (dvd_prime_pow prime_X _).mp hq
  have h := eq_of_monic_of_associated (hm.map _) (monic_X_pow j) hj
  have hx := congrArg natDegree h
  rw [hm.natDegree_map,natDegree_X_pow] at hx
  exact hx.symm ▸ h

end Oka.Cartan
