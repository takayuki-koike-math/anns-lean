module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Ideal.Operations

/-! The top two coefficients of a translated polynomial, over an arbitrary commutative ring. -/

@[expose] public section
noncomputable section
namespace Oka.Polarization
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
open Polynomial
variable {A : Type} [CommRing A] {I K : Ideal A} {n : ℕ} {P : A[X]}

theorem coefficient (h : P.natDegree ≤ n + 1) (w : A) :
    (taylor w P - P).coeff n = (↑(n + 1 : ℕ) : A) * P.coeff (n + 1) * w := by
  have l : (hasseDeriv n P).natDegree < 2 :=
    lt_of_le_of_lt (natDegree_hasseDeriv_le P n) (by omega)
  rw [coeff_sub, taylor_coeff, eval_eq_sum_range' l, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, hasseDeriv_coeff, hasseDeriv_coeff,
    Nat.zero_add, Nat.one_add, Nat.choose_succ_self_right, Nat.choose_self]
  simp

theorem degree (h : P.natDegree ≤ n + 1) (w : A) : (taylor w P - P).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub, sub_eq_zero]
  rcases (show P.natDegree ≤ k from by omega).eq_or_lt with e | l
  · rw [← e, coeff_taylor_natDegree, leadingCoeff]
  · rw [coeff_eq_zero_of_natDegree_lt l, coeff_eq_zero_of_natDegree_lt]
    simpa using l
end Oka.Polarization
