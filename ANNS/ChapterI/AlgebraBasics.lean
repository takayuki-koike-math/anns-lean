module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-! # ANNS I.5.1–2: basic commutative-algebra vocabulary and examples

We use mathlib's predicates, including a separate `IsDomain` hypothesis for a PID or UFD.
The examples distinguish prime, maximal, and radical ideals; they also exhibit the
standard integer and polynomial rings requested by the open-ended exercises.
-/

@[expose] public section

namespace ANNS.ChapterI

variable {R : Type*} [CommRing R]

/-- I.5.1: the usual definition of a prime ideal. -/
theorem miniExercise_5_1_prime (I : Ideal R) :
    I.IsPrime ↔ I ≠ ⊤ ∧ ∀ x y : R, x * y ∈ I → x ∈ I ∨ y ∈ I :=
  Ideal.isPrime_iff

/-- I.5.1: a maximal ideal is a maximal proper ideal. -/
theorem miniExercise_5_1_maximal (I : Ideal R) :
    I.IsMaximal ↔ IsCoatom I := Ideal.isMaximal_def

/-- I.5.1: membership in the radical means that some power belongs to the ideal. -/
theorem miniExercise_5_1_radical (I : Ideal R) (x : R) :
    x ∈ I.radical ↔ ∃ n : ℕ, x ^ n ∈ I := Ideal.mem_radical_iff

/-- I.5.1 example: every rational prime generates a prime ideal of `ℤ`. -/
theorem miniExercise_5_1_integer_prime (p : ℕ) (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsPrime := by
  apply (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).2
  simpa using (Int.prime_iff_natAbs_prime.mpr (by simpa using hp))

/-- I.5.1 example: the same integer ideal is maximal. -/
theorem miniExercise_5_1_integer_maximal (p : ℕ) (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal := by
  exact PrincipalIdealRing.isMaximal_of_irreducible
    (Int.prime_iff_natAbs_prime.mpr (by simpa using hp)).irreducible

/-- I.5.1 example: `√((p)^n) = (p)` for a prime integer `p` and `n > 0`. -/
theorem miniExercise_5_1_integer_radical (p n : ℕ) (hp : p.Prime) (hn : n ≠ 0) :
    ((Ideal.span {(p : ℤ)}) ^ n).radical = Ideal.span {(p : ℤ)} := by
  rw [Ideal.radical_pow _ hn, (miniExercise_5_1_integer_prime p hp).radical]

/-- I.5.1 counterexample: `(4)` is not prime, since `2 * 2 ∈ (4)` but `2 ∉ (4)`. -/
theorem miniExercise_5_1_four_not_prime : ¬ (Ideal.span {(4 : ℤ)}).IsPrime := by
  intro h
  have htwo : (2 : ℤ) ∈ Ideal.span {(4 : ℤ)} :=
    (h.mem_or_mem (x := 2) (y := 2) (by norm_num [Ideal.mem_span_singleton])).elim id id
  norm_num [Ideal.mem_span_singleton] at htwo

/-- I.5.2: Noetherian means that every ideal is finitely generated. -/
theorem miniExercise_5_2_noetherian :
    IsNoetherianRing R ↔ ∀ I : Ideal R, I.FG := isNoetherianRing_iff_ideal_fg R

/-- I.5.2: a domain is nontrivial and has no zero divisors. -/
theorem miniExercise_5_2_domain [IsDomain R] (x y : R) :
    x * y = 0 ↔ x = 0 ∨ y = 0 := mul_eq_zero

/-- I.5.2: every ideal in a principal ideal domain has one generator. -/
theorem miniExercise_5_2_principal [IsPrincipalIdealRing R] (I : Ideal R) :
    ∃ x : R, Ideal.span {x} = I := by
  obtain ⟨x, hx⟩ := IsPrincipalIdealRing.principal I
  exact ⟨x, hx.symm⟩

/-- I.5.2: nonzero elements of a UFD factor into primes, up to a unit. -/
theorem miniExercise_5_2_factorization [UniqueFactorizationMonoid R] (x : R) (hx : x ≠ 0) :
    ∃ f : Multiset R, (∀ p ∈ f, Prime p) ∧ Associated f.prod x :=
  UniqueFactorizationMonoid.exists_prime_factors x hx

/-- I.5.2: prime factorizations are unique up to order and multiplication by units. -/
theorem miniExercise_5_2_factorization_unique [IsDomain R] {f g : Multiset R}
    (hf : ∀ p ∈ f, Prime p) (hg : ∀ p ∈ g, Prime p)
    (h : Associated f.prod g.prod) : Multiset.Rel Associated f g :=
  prime_factors_unique hf hg h

/-- I.5.2 examples: the integers are a Noetherian integral domain, a PID, and a UFD. -/
theorem miniExercise_5_2_integers :
    IsNoetherianRing ℤ ∧ IsDomain ℤ ∧ IsPrincipalIdealRing ℤ ∧
      UniqueFactorizationMonoid ℤ := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- I.5.2 examples: a polynomial ring in one variable over a field is a PID and a UFD. -/
theorem miniExercise_5_2_polynomial (K : Type*) [Field K] :
    IsNoetherianRing (Polynomial K) ∧ IsDomain (Polynomial K) ∧
      IsPrincipalIdealRing (Polynomial K) ∧ UniqueFactorizationMonoid (Polynomial K) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

end ANNS.ChapterI
