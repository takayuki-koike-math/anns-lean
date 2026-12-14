module

public import Mathlib.RingTheory.Filtration

/-! # ANNS I.5: Artin--Rees and Krull intersection -/

@[expose] public section

namespace ANNS.ChapterI

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
variable [IsNoetherianRing R] [Module.Finite R M]

/-- ANNS Proposition I.5.14, with exactly the book's filtration formula. -/
theorem proposition_5_14 (I : Ideal R) (N : Submodule R M) :
    ∃ k : ℕ, ∀ n ≥ k, I ^ n • ⊤ ⊓ N = I ^ (n-k) • (I ^ k • ⊤ ⊓ N) :=
  I.exists_pow_inf_eq_pow_smul N

/-- ANNS Theorem I.5.15. The intersection is a submodule, so `⊥` is the zero submodule. -/
theorem theorem_5_15 (I : Ideal R) (hI : I ≤ Ring.jacobson R) :
    (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) = ⊥ :=
  I.iInf_pow_smul_eq_bot_of_le_jacobson hI

/-- The local-ring specialization of ANNS Theorem I.5.15 used in analytic algebra. -/
theorem theorem_5_15_local [IsLocalRing R] (I : Ideal R) (hI : I ≠ ⊤) :
    (⨅ n : ℕ, I ^ n • ⊤ : Submodule R M) = ⊥ :=
  I.iInf_pow_smul_eq_bot_of_isLocalRing hI

end ANNS.ChapterI
