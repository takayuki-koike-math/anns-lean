module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian

/-! # ANNS I.5.12 and the quotient-Rees construction for I.5.13

Rees objects use finite-support coefficient realizations inside `R[X]` and
`PolynomialModule R M`. The identification of the associated-graded quotient
with the direct sum of successive quotients, including its graded module, is
proved in `ANNS.ChapterI.AssociatedGrading`.
-/

@[expose] public noncomputable section

namespace ANNS.Rees

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The Rees module, with its actual action by the Rees algebra. -/
abbrev module (I : Ideal R) (M : Type*) [AddCommGroup M] [Module R M] :=
  (I.stableFiltration (⊤ : Submodule R M)).submodule

theorem mem_module_iff (I : Ideal R) (p : PolynomialModule R M) :
    p ∈ module I M ↔ ∀ n, p.coeff n ∈ I ^ n • (⊤ : Submodule R M) := Iff.rfl

/-- The degree-one monomials of any ideal-generating set generate the Rees algebra. -/
theorem generators (I : Ideal R) (s : Set R) (hs : Ideal.span s = I) :
    Algebra.adjoin R (Polynomial.monomial 1 '' s) = reesAlgebra I := by
  rw [← adjoin_monomial_eq_reesAlgebra, ← hs, Submodule.map_span, Algebra.adjoin_span]

/-- Finite generation of the Rees module follows from stability of the adic filtration. -/
theorem module_fg [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) :
    (module I M).FG :=
  ((I.stableFiltration (⊤ : Submodule R M)).submodule_fg_iff_stable
    (fun _ => IsNoetherian.noetherian _)).mpr (I.stableFiltration_stable ⊤)

/-- A homogeneous piece of the Rees algebra. -/
def homogeneous (I : Ideal R) (n : ℕ) (r : ↥(I ^ n)) : reesAlgebra I :=
  ⟨Polynomial.monomial n r, reesAlgebra.monomial_mem.mpr r.property⟩

theorem homogeneous_mul (I : Ideal R) (m n : ℕ) (r : ↥(I ^ m)) (s : ↥(I ^ n)) :
    homogeneous I m r * homogeneous I n s =
      homogeneous I (m + n) ⟨r * s, by
        rw [pow_add]; exact Ideal.mul_mem_mul r.property s.property⟩ := by
  apply Subtype.ext
  exact Polynomial.monomial_mul_monomial _ _ _ _

/-- Every Rees polynomial is the finite sum of its homogeneous components. -/
theorem homogeneous_decomposition (I : Ideal R) (p : reesAlgebra I) :
    p = ∑ n ∈ p.val.support, homogeneous I n ⟨p.val.coeff n, p.property n⟩ :=
  reesAlgebra.as_sum_support p

/-- A homogeneous piece of the Rees module. -/
def moduleHomogeneous (I : Ideal R) (n : ℕ)
    (m : ↥(I ^ n • (⊤ : Submodule R M))) : module I M :=
  ⟨PolynomialModule.single R n m, by
    intro j
    simp only [PolynomialModule.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst j; exact m.property
    · exact Submodule.zero_mem _⟩

/-- The Rees action adds degrees, as required for a graded module. -/
theorem homogeneous_smul (I : Ideal R) (i j : ℕ) (r : ↥(I ^ i))
    (m : ↥(I ^ j • (⊤ : Submodule R M))) :
    homogeneous I i r • moduleHomogeneous I j m =
      moduleHomogeneous I (i + j) ⟨(r : R) • (m : M), by
        rw [pow_add, mul_smul]
        exact Submodule.smul_mem_smul r.property m.property⟩ := by
  apply Subtype.ext
  exact PolynomialModule.monomial_smul_single i (r : R) j (m : M)

/-- A finite, homogeneous decomposition for every element of the Rees module. -/
theorem module_decomposition (I : Ideal R) (p : module I M) :
    p = ∑ n ∈ p.val.coeff.support,
      moduleHomogeneous I n ⟨p.val.coeff n, p.property n⟩ := by
  apply Subtype.ext
  simp only [Submodule.coe_sum, moduleHomogeneous]
  apply PolynomialModule.ext
  simpa only [PolynomialModule.coeff_sum, PolynomialModule.coeff_single, Finsupp.sum]
    using p.val.coeff.sum_single.symm

/-- Quotient-Rees model used in constructing the associated graded ring. -/
abbrev gradedQuotient (I : Ideal R) :=
  reesAlgebra I ⧸ I.map (algebraMap R (reesAlgebra I))

/-- The quotient kills exactly the coefficients in the next ideal power. -/
theorem gradedQuotient_relation (I : Ideal R) (p : reesAlgebra I) :
    p ∈ I.map (algebraMap R (reesAlgebra I)) ↔
      ∀ n, p.val.coeff n ∈ I ^ (n + 1) :=
  mem_map_algebraMap_reesAlgebra_iff p

end ANNS.Rees

namespace ANNS.ChapterI

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- ANNS I.5.12: the Rees algebra is Noetherian. -/
theorem example_5_12_ring [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (reesAlgebra I) := inferInstance

/-- ANNS I.5.12: the Rees module of a finite module is finite. -/
theorem example_5_12_module [IsNoetherianRing R] [Module.Finite R M] (I : Ideal R) :
    Module.Finite (reesAlgebra I) (ANNS.Rees.module I M) :=
  Module.Finite.iff_fg.mpr (ANNS.Rees.module_fg I)

/-- The Noetherian quotient-Rees ring for I.5.13. See `AssociatedGrading` for the
direct-sum identification and the associated graded module. -/
theorem example_5_13_quotient [IsNoetherianRing R] (I : Ideal R) :
    IsNoetherianRing (ANNS.Rees.gradedQuotient I) :=
  inferInstance

end ANNS.ChapterI
