module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.Polynomial.BigOperators

/-! # Leading coefficients after linear substitution

The elementary polynomial calculation used for the linear version of Noether
normalization. Zero slopes are allowed; a bound on degrees is enough.
-/

@[expose] public noncomputable section

namespace ANNS.LinearNormalization

open Finset

variable {ι R S : Type*} [CommRing R] [CommRing S]

/-- The coefficient at the sum of degree bounds is the product of the coefficients. -/
theorem coeff_prod_sum (s : Finset ι) (p : ι → Polynomial S) (d : ι → ℕ)
    (h : ∀ i ∈ s, (p i).natDegree ≤ d i) :
    (∏ i ∈ s, p i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (p i).coeff (d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, prod_insert ha]
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le (h a (mem_insert_self a s))
      ((Polynomial.natDegree_prod_le _ _).trans
        (sum_le_sum fun i hi => h i (mem_insert_of_mem hi)))]
    rw [ih (fun i hi => h i (mem_insert_of_mem hi))]

variable (r : R →+* S) (p : ι → Polynomial S) (hp : ∀ i, (p i).natDegree ≤ 1)

include hp

/-- Substituting polynomials of degree at most one into a monomial respects total degree. -/
theorem substituted_monomial_degree (d : ι →₀ ℕ) (a : R) :
    ((MvPolynomial.eval₂Hom (Polynomial.C.comp r) p)
      (MvPolynomial.monomial d a)).natDegree ≤ d.degree := by
  classical
  rw [MvPolynomial.eval₂Hom_monomial]
  change (Polynomial.C (r a) * ∏ i ∈ d.support, p i ^ d i).natDegree ≤ d.degree
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_prod_le _ _).trans
  simpa [Finsupp.degree_apply, Finsupp.sum] using
    (sum_le_sum fun i (_ : i ∈ d.support) => Polynomial.natDegree_pow_le_of_le (d i) (hp i))

/-- The top possible coefficient of the substituted monomial. -/
theorem substituted_monomial_coeff (d : ι →₀ ℕ) (a : R) :
    ((MvPolynomial.eval₂Hom (Polynomial.C.comp r) p)
      (MvPolynomial.monomial d a)).coeff d.degree =
      MvPolynomial.eval₂ r (fun i => (p i).coeff 1) (MvPolynomial.monomial d a) := by
  classical
  rw [MvPolynomial.eval₂Hom_monomial, MvPolynomial.eval₂_monomial]
  change (Polynomial.C (r a) * ∏ i ∈ d.support, p i ^ d i).coeff d.degree = _
  rw [Polynomial.coeff_C_mul]
  congr 1
  change (∏ i ∈ d.support, p i ^ d i).coeff (∑ i ∈ d.support, d i) = _
  rw [coeff_prod_sum _ _ _ (fun i _ => by
    simpa using Polynomial.natDegree_pow_le_of_le (d i) (hp i))]
  apply prod_congr rfl
  intro i _
  simpa using (Polynomial.coeff_pow_of_natDegree_le (m := d i) (hp i))

/-- Degree bound for a polynomial after linear substitution. -/
theorem substituted_degree (f : MvPolynomial ι R) :
    ((MvPolynomial.eval₂Hom (Polynomial.C.comp r) p) f).natDegree ≤ f.totalDegree := by
  classical
  nth_rw 1 [← f.support_sum_monomial_coeff]
  rw [map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro d hd
  exact (substituted_monomial_degree r p hp d (f.coeff d)).trans
    (MvPolynomial.le_totalDegree hd)

/-- The top possible coefficient is the leading homogeneous part evaluated on the slopes. -/
theorem substituted_top_coeff (f : MvPolynomial ι R) :
    ((MvPolynomial.eval₂Hom (Polynomial.C.comp r) p) f).coeff f.totalDegree =
      MvPolynomial.eval₂ r (fun i => (p i).coeff 1)
        (MvPolynomial.homogeneousComponent f.totalDegree f) := by
  classical
  nth_rw 1 [← f.support_sum_monomial_coeff]
  rw [map_sum, Polynomial.finsetSum_coeff]
  rw [MvPolynomial.homogeneousComponent_apply, MvPolynomial.eval₂_sum, sum_filter]
  apply sum_congr rfl
  intro d hd
  split_ifs with h
  · rw [← h]
    exact substituted_monomial_coeff r p hp d (f.coeff d)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt
      ((substituted_monomial_degree r p hp d (f.coeff d)).trans_lt
        (lt_of_le_of_ne (MvPolynomial.le_totalDegree hd) h))

end ANNS.LinearNormalization
