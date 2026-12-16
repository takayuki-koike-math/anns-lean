module

public import ANNS.ChapterIII.RegularOrder

/-! # ANNS III.1.26. Weierstrass polynomials in coordinates -/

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

open Oka (finiteCoefficientPolynomial finiteCoefficientPolynomial_coeff
  finiteCoefficientPolynomial_map finiteCoefficientPolynomial_degree_lt)

/-- Monic of degree N, with specialization w^N on the distinguished axis. -/
def Distinguished (P : Polynomial (HolGerm V)) (N : ℕ) : Prop :=
  P.Monic ∧ P.natDegree = N ∧ P.map value = X ^ N

theorem Distinguished.monic (h : Distinguished P N) : P.Monic := h.1
theorem Distinguished.natDegree (h : Distinguished P N) : P.natDegree = N := h.2.1
theorem Distinguished.degree (h : Distinguished P N) : P.degree = (N : WithBot ℕ) :=
  (degree_eq_natDegree h.monic.ne_zero).trans (congrArg _ h.natDegree)
theorem Distinguished.center (h : Distinguished P N) : P.map value = X ^ P.natDegree :=
  by rw [h.natDegree,h.2.2]
theorem Distinguished.lower (h : Distinguished P N) {i : ℕ} (hi : i < N) :
    value (P.coeff i) = 0 := by
  rw [← coeff_map,h.2.2,coeff_X_pow,ite_eq_right (ne_of_lt hi)]

theorem Distinguished.expand (h : Distinguished P N) :
    P = X^N + finiteCoefficientPolynomial P.coeff N := by
  ext i
  rw [coeff_add,coeff_X_pow,finiteCoefficientPolynomial_coeff]
  rcases lt_trichotomy i N with hi | rfl | hi
  · simp [hi,hi.ne]
  · simpa using (h.natDegree ▸ h.monic.coeff_natDegree : P.coeff i = 1)
  · have e := coeff_eq_zero_of_natDegree_lt (h.natDegree.trans_lt hi)
    simp [e,hi.ne',not_lt.mpr hi.le]

theorem distinguished_of_expansion (a : ℕ → HolGerm V)
    (ha : ∀ i < N, value (a i) = 0) :
    Distinguished (X^N + finiteCoefficientPolynomial a N) N := by
  have hm := monic_X_pow_add (finiteCoefficientPolynomial_degree_lt a N)
  have e : (X^N + finiteCoefficientPolynomial a N).map value = X ^ N := by
    rw [Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,finiteCoefficientPolynomial_map]
    have hz : finiteCoefficientPolynomial (fun i ↦ value (a i)) N = 0 := by
      ext i
      rw [finiteCoefficientPolynomial_coeff,coeff_zero]
      split <;> [exact ha _ ‹_›;rfl]
    rw [hz,add_zero]
  exact ⟨hm,by rw [← hm.natDegree_map value,e,natDegree_X_pow],e⟩

theorem finiteCoefficientPolynomial_eq_sum {R : Type} [CommRing R] (a : ℕ → R) (n : ℕ) :
    finiteCoefficientPolynomial a n = ∑ j ∈ Finset.range n, C (a j) * X ^ j := by
  induction n with
  | zero => simp [finiteCoefficientPolynomial]
  | succ n ih => rw [finiteCoefficientPolynomial,ih,Finset.sum_range_succ]

theorem distinguished_iff (P : Polynomial (HolGerm V)) (n : ℕ) :
    Distinguished P n ↔ ∃ a : ℕ → HolGerm V, (∀ j < n, value (a j) = 0) ∧
      P = X^n + ∑ j ∈ Finset.range n, C (a j) * X ^ j := by
  constructor
  · intro h
    exact ⟨P.coeff,fun _ ↦ h.lower,by rw [← finiteCoefficientPolynomial_eq_sum];exact h.expand⟩
  · rintro ⟨a,h,rfl⟩
    rw [← finiteCoefficientPolynomial_eq_sum]
    exact distinguished_of_expansion _ h

theorem distinguished_zero_iff : Distinguished P 0 ↔ P = 1 := by
  constructor
  · intro h
    simpa only [pow_zero,finiteCoefficientPolynomial,add_zero] using h.expand
  · rintro rfl
    exact ⟨monic_one,natDegree_one,by simp⟩

theorem value_injective [Subsingleton V] : Function.Injective (value (V := V)) := by
  intro u v h
  apply Subtype.ext
  rw [← u.representative_germ,← v.representative_germ]
  apply Germ.coe_eq.mpr
  apply Eventually.of_forall
  intro x
  rw [Subsingleton.elim x 0]
  exact (congrArg Germ.value u.representative_germ).trans
    (h.trans (congrArg Germ.value v.representative_germ).symm)

theorem distinguished_point_iff [Subsingleton V] : Distinguished P N ↔ P = X^N := by
  constructor
  · intro h
    apply Polynomial.map_injective _ value_injective
    rw [Polynomial.map_pow,Polynomial.map_X,h.2.2]
  · rintro rfl
    exact ⟨monic_X_pow _,natDegree_X_pow _,by simp⟩

end ANNS.ChapterIII.Weierstrass
