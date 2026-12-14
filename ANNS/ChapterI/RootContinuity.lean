module

public import ANNS.ChapterI.Polynomials
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Fin

/-! # ANNS I.1.3 and Exercise I.1(i): continuity of unordered roots

The proof follows the Appendix: the coefficient map is a continuous proper
surjection, and its fibers are precisely the permutations of the root tuples.
The symmetric power carries the quotient topology of `ℂⁿ`.
-/

@[expose] public section

open Polynomial Function Set Topology
open scoped BigOperators

namespace ANNS.RootContinuity

variable {n : ℕ}

/-- The monic polynomial with prescribed lower coefficients, in increasing degree order. -/
noncomputable def coefficientPolynomial (a : Fin n → ℂ) : Polynomial.MonicDegreeEq ℂ n :=
  (Polynomial.MonicDegreeEq.freeMonic ℂ n).map (MvPolynomial.eval a)

@[simp] theorem coefficientPolynomial_coeff (a : Fin n → ℂ) (i : Fin n) :
    (coefficientPolynomial a).val.coeff i = a i := by
  simp [coefficientPolynomial, Polynomial.coeff_freeMonic, i.isLt]

/-- A polynomial of degree `n` is determined by its `n` lower coefficients and monicity. -/
theorem monic_eq_of_lower_coeff (p q : Polynomial.MonicDegreeEq ℂ n)
    (h : ∀ i : Fin n, p.val.coeff i = q.val.coeff i) : p = q := by
  apply Subtype.ext
  ext k
  by_cases hk : k < n
  · exact h ⟨k,hk⟩
  · rw [p.coeff_of_ge k (Nat.le_of_not_gt hk), q.coeff_of_ge k (Nat.le_of_not_gt hk)]

/-- The polynomial with the prescribed ordered roots. -/
noncomputable def rootPolynomial (z : Fin n → ℂ) : ℂ[X] :=
  ∏ i, (X - C (z i))

theorem rootPolynomial_monic (z : Fin n → ℂ) : (rootPolynomial z).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (z i))

@[simp] theorem rootPolynomial_natDegree (z : Fin n → ℂ) :
    (rootPolynomial z).natDegree = n := by
  simp [rootPolynomial, natDegree_prod, X_sub_C_ne_zero]

/-- The root-to-coefficient map (Vieta's map), without ordering the resulting roots. -/
noncomputable def coefficients (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (rootPolynomial z).coeff i

theorem coefficientPolynomial_coefficients (z : Fin n → ℂ) :
    (coefficientPolynomial (coefficients z)).val = rootPolynomial z := by
  exact congrArg Subtype.val (monic_eq_of_lower_coeff _
    (Polynomial.MonicDegreeEq.mk _ (rootPolynomial_monic z) (rootPolynomial_natDegree z))
    (fun i => by simp [coefficients]))

theorem continuous_coeff_linear (i : Fin n) (k : ℕ) :
    Continuous (fun z : Fin n → ℂ => (X - C (z i) : ℂ[X]).coeff k) := by
  simp only [coeff_sub, coeff_X, coeff_C]
  split_ifs <;> fun_prop

theorem continuous_coeff_product (s : Finset (Fin n)) (k : ℕ) :
    Continuous (fun z : Fin n → ℂ => (∏ i ∈ s, (X - C (z i) : ℂ[X])).coeff k) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simpa only [Finset.prod_empty] using
      (continuous_const : Continuous (fun _ : Fin n → ℂ => (1 : ℂ[X]).coeff k))
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, coeff_mul]
    exact continuous_finsetSum _ fun p _ => (continuous_coeff_linear i p.1).mul (ih p.2)

/-- Vieta's coefficient map is continuous. -/
theorem coefficients_continuous : Continuous (coefficients (n := n)) := by
  apply continuous_pi
  intro i
  exact continuous_coeff_product Finset.univ i

/-- Cauchy's bound, uniformly over the coordinates of an ordered root tuple. -/
theorem norm_le_coefficients (z : Fin n → ℂ) : ‖z‖ ≤ 1 + ‖coefficients z‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply ANNS.ChapterI.lemma_1_2_real (rootPolynomial z) (rootPolynomial_monic z)
    ‖coefficients z‖ (norm_nonneg _)
  · intro k hk
    rw [rootPolynomial_natDegree] at hk
    exact norm_le_pi_norm (coefficients z) ⟨k,hk⟩
  · simp [Polynomial.IsRoot, rootPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Finset.prod_eq_zero (Finset.mem_univ i)]

/-- The ordered coefficient map is proper by the Cauchy bound. -/
theorem coefficients_proper : IsProperMap (coefficients (n := n)) := by
  apply isProperMap_iff_isCompact_preimage.mpr
  refine ⟨coefficients_continuous, ?_⟩
  intro K hK
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  apply (isCompact_closedBall (0 : Fin n → ℂ) (1 + R)).of_isClosed_subset
    (hK.isClosed.preimage coefficients_continuous)
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_coefficients z).trans (add_le_add_right (hR _ hz) 1)

/-- The unordered tuple, retaining the multiplicity of each root. -/
def rootMultiset (z : Fin n → ℂ) : Multiset ℂ := List.ofFn z

theorem rootPolynomial_eq_multiset_prod (z : Fin n → ℂ) :
    rootPolynomial z = ((rootMultiset z).map (fun a => X - C a)).prod := by
  simp [rootPolynomial, rootMultiset, List.prod_ofFn]

@[simp] theorem rootPolynomial_roots (z : Fin n → ℂ) :
    (rootPolynomial z).roots = rootMultiset z := by
  rw [rootPolynomial_eq_multiset_prod, roots_multiset_prod_X_sub_C]

theorem coefficients_eq_iff (z w : Fin n → ℂ) :
    coefficients z = coefficients w ↔ rootMultiset z = rootMultiset w := by
  constructor
  · intro h
    have hp := congrArg (fun a => (coefficientPolynomial a).val.roots) h
    simpa only [coefficientPolynomial_coefficients, rootPolynomial_roots] using hp
  · intro h
    funext i
    simp only [coefficients, rootPolynomial_eq_multiset_prod, h]

/-- Equality of coefficient tuples is exactly permutation of the root lists. -/
theorem coefficients_eq_iff_perm (z w : Fin n → ℂ) :
    coefficients z = coefficients w ↔ (List.ofFn z).Perm (List.ofFn w) := by
  rw [coefficients_eq_iff]
  exact Multiset.coe_eq_coe

theorem exists_tuple_of_card (s : Multiset ℂ) (h : s.card = n) :
    ∃ z : Fin n → ℂ, rootMultiset z = s := by
  obtain ⟨l, rfl⟩ := Quotient.exists_rep s
  change l.length = n at h
  subst n
  exact ⟨l.get, by simp [rootMultiset, List.ofFn_get]⟩

theorem coefficients_surjective : Function.Surjective (coefficients (n := n)) := by
  intro a
  let p := coefficientPolynomial a
  have hs := IsAlgClosed.splits p.val
  obtain ⟨z, hz⟩ := exists_tuple_of_card p.val.roots
    (hs.natDegree_eq_card_roots.symm.trans p.natDegree)
  have hp : rootPolynomial z = p.val := by
    rw [rootPolynomial_eq_multiset_prod, hz]
    exact (hs.eq_prod_roots_of_monic p.monic).symm
  exact ⟨z, funext (fun i => by simp [coefficients, hp, p])⟩

/-- The symmetric power, equipped with the quotient topology from the space of ordered roots.
`coefficients_eq_iff_perm` identifies its equivalence relation with permutation of root lists. -/
abbrev SymmetricRootSpace (n : ℕ) := Quotient (Setoid.ker (coefficients (n := n)))

/-- Appendix, solution of Exercise I.1(i): the Vieta map is a homeomorphism. -/
noncomputable def coefficientHomeomorph (n : ℕ) : SymmetricRootSpace n ≃ₜ (Fin n → ℂ) :=
  Topology.IsQuotientMap.homeomorph (f := ⟨coefficients, coefficients_continuous⟩)
    (coefficients_proper.isClosedMap.isQuotientMap coefficients_continuous
      coefficients_surjective)

/-- The unordered roots of a monic polynomial with given coefficient vector. -/
noncomputable def unorderedRoots (a : Fin n → ℂ) : SymmetricRootSpace n :=
  (coefficientHomeomorph n).symm a

/-- The quotient relation is precisely equality of roots with multiplicities. -/
theorem quotient_eq_iff (z w : Fin n → ℂ) :
    (Quotient.mk _ z : SymmetricRootSpace n) = Quotient.mk _ w ↔
      (List.ofFn z).Perm (List.ofFn w) := by
  exact Quotient.eq.trans (coefficients_eq_iff_perm z w)

/-- Recover the unordered tuple from its coefficients. -/
@[simp] theorem unorderedRoots_coefficients (z : Fin n → ℂ) :
    unorderedRoots (coefficients z) = Quotient.mk _ z := by
  apply (coefficientHomeomorph n).injective
  simp [unorderedRoots, coefficientHomeomorph]
  rfl

/-- Decode the root multiplicities from a point of the symmetric power. -/
noncomputable def rootsMultiset (r : SymmetricRootSpace n) : Multiset ℂ :=
  Quotient.lift rootMultiset (fun z w h => (coefficients_eq_iff z w).mp h) r

/-- The inverse Vieta map gives the actual polynomial roots with multiplicity. -/
theorem rootsMultiset_unorderedRoots (a : Fin n → ℂ) :
    rootsMultiset (unorderedRoots a) = (coefficientPolynomial a).val.roots := by
  obtain ⟨z, rfl⟩ := coefficients_surjective a
  rw [unorderedRoots_coefficients, coefficientPolynomial_coefficients, rootPolynomial_roots]
  rfl

/-- Continuity for an arbitrary topological parameter space. -/
theorem continuous_unorderedRoots {T : Type*} [TopologicalSpace T] (a : T → Fin n → ℂ)
    (ha : ∀ i, Continuous (fun t => a t i)) :
    Continuous (fun t => unorderedRoots (a t)) :=
  (coefficientHomeomorph n).symm.continuous.comp (continuous_pi ha)

end ANNS.RootContinuity

namespace ANNS.ChapterI

/-- ANNS Lemma I.1.3. The parameter space may be any topological space. -/
theorem lemma_1_3 {T : Type*} [TopologicalSpace T] {n : ℕ} (a : T → Fin n → ℂ)
    (ha : ∀ i, Continuous (fun t => a t i)) :
    Continuous (fun t => RootContinuity.unorderedRoots (a t)) :=
  RootContinuity.continuous_unorderedRoots a ha

end ANNS.ChapterI
