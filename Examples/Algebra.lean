import ANNS
import Mathlib.Data.ZMod.Basic

open CategoryTheory CategoryTheory.Abelian

-- Exercise I.7: the actual holomorphic-function ring of any nonempty open domain.
example {U : Set ℂ} (hU : IsOpen U) (hne : U.Nonempty) :
    ¬ IsNoetherianRing (ANNS.HolomorphicFunctionRing.ring U) :=
  ANNS.HolomorphicFunctionRing.not_noetherian hU hne

-- An explicit ideal in O(C), with the Appendix's finite-integer-support condition.
example : ¬ ANNS.EntireNonNoetherian.finiteIntegerSupport.FG :=
  ANNS.EntireNonNoetherian.not_finitely_generated

-- Integer ideals: a genuinely nonprime ideal and a radical computation.
example : ¬ (Ideal.span {(4 : ℤ)}).IsPrime := ANNS.ChapterI.miniExercise_5_1_four_not_prime

example : ((Ideal.span {(2 : ℤ)}) ^ 3).radical = Ideal.span {(2 : ℤ)} :=
  ANNS.ChapterI.miniExercise_5_1_integer_radical 2 3 (by norm_num) (by decide)

-- The actual Appendix counterexample, not just existence of some non-Noetherian ring.
example : ¬ (ANNS.ChapterI.InfinitePolynomial.variableIdeal ℂ).FG :=
  ANNS.ChapterI.InfinitePolynomial.variableIdeal_not_fg ℂ

-- Both derived-functor calculations accept concrete cyclic groups downstream.
noncomputable example :
    ((Tor' (ModuleCat ℤ) 1).obj (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).obj
      (ModuleCat.of ℤ (ZMod 6)) ≃ₗ[ℤ] Submodule.torsionBy ℤ (ZMod 6) 2 :=
  ANNS.ChapterI.miniExercise_5_5 2 (ZMod 6) (by norm_num [mem_nonZeroDivisors_iff_ne_zero])

example : Nonempty (Ext (ModuleCat.of ℤ (ZMod 6)) (ModuleCat.of ℤ ℤ) 1 ≃+
    Submodule.torsion ℤ (ZMod 6)) := ANNS.ChapterI.miniExercise_5_6 (ZMod 6)

-- The PID generalization also applies to polynomial rings over fields.
example (K : Type) [Field K] (M : Type) [AddCommGroup M] [Module (Polynomial K) M]
    [Module.Finite (Polynomial K) M] :
    Nonempty (Ext (ModuleCat.of (Polynomial K) M) (ModuleCat.of (Polynomial K) (Polynomial K)) 1
      ≃+ Submodule.torsion (Polynomial K) M) := ANNS.ChapterI.miniExercise_5_6_pid _ _

-- Duality has no finite-dimensionality restriction.
noncomputable example (K A B C : Type*) [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] (f : A →ₗ[K] B) (g : B →ₗ[K] C) (h : g.comp f = 0) :
    ANNS.DualHomology.Dual (M := K) f g h ≃ₗ[K]
      (ANNS.DualHomology.Homology f g h →ₗ[K] K) := ANNS.ChapterI.corollary_5_9 f g h

noncomputable example :
    AdicCompletion (MvPolynomial.idealOfVars PUnit ℂ) (MvPolynomial PUnit ℂ) ≃ₐ[ℂ]
      PowerSeries ℂ := ANNS.ChapterI.miniExercise_5_11

example : (MvPolynomial.idealOfVars PUnit ℂ).map
    (ANNS.PowerSeriesCompletion.polynomialPresentation ℂ).toRingHom =
      Ideal.span {(Polynomial.X : Polynomial ℂ)} :=
  ANNS.PowerSeriesCompletion.polynomialPresentation_ideal ℂ

example (I : Ideal ℤ) : Module.Finite (reesAlgebra I) (ANNS.Rees.module I (ℤ × ℤ)) :=
  ANNS.ChapterI.example_5_12_module I

example (n : ℕ) : IsNoetherianRing (MvPowerSeries (Fin n) ℂ) :=
  ANNS.ChapterI.example_5_18_noetherian n

-- A specified generating family yields linear normalization with exactly d parameters.
example (R : Type*) [CommRing R] [IsDomain R] [Algebra ℂ R]
    (n d : ℕ) (x : Fin n → R) (hx : Algebra.adjoin ℂ (Set.range x) = ⊤)
    (hd : Algebra.trdeg ℂ (FractionRing R) = d) :
    ∃ c : Fin d → Fin n → ℂ,
      AlgebraicIndependent ℂ (fun i => ∑ j, c i j • x j) ∧
      (MvPolynomial.aeval (R := ℂ) (fun i => ∑ j, c i j • x j)).IsIntegral :=
  ANNS.ChapterI.theorem_5_10 ℂ R n d x hx hd

-- Concrete associated graded rings and modules expose the standard mathlib interfaces.
noncomputable example : GradedAlgebra (ANNS.AssociatedGraded.degree (Ideal.span {(2 : ℤ)})) :=
  inferInstance

example : Module.Finite (ANNS.Rees.gradedQuotient (Ideal.span {(2 : ℤ)}))
    (ANNS.AssociatedGraded.gradedModule (Ideal.span {(2 : ℤ)}) (ℤ × ℤ)) :=
  ANNS.ChapterI.example_5_13_module _

example : SetLike.GradedSMul
    (ANNS.AssociatedGraded.degree (Ideal.span {(2 : ℤ)}))
    (ANNS.AssociatedGraded.moduleDegree (Ideal.span {(2 : ℤ)}) (ℤ × ℤ)) := inferInstance

example (A : Type*) [CommRing A] [Algebra ℂ A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (m : ℕ)
    (w : Fin m → ℕ) (x : Fin m → A) (hx : ∀ i, x i ∈ 𝒜 (w i))
    (hw : ∀ i, w i ≠ 0) (hgen : Algebra.adjoin ℂ (Set.range x) = ⊤) (n : ℕ) :
    Module.Finite ℂ (𝒜 n) := ANNS.Hilbert.component_finite 𝒜 w x hx hw hgen n

-- The actual Hilbert polynomial requires no supplied series identity.
example (A : Type*) [CommRing A] [Algebra ℂ A] [IsNoetherianRing A]
    (𝒜 : ℕ → Submodule ℂ A) [GradedAlgebra 𝒜] (m : ℕ)
    (x : Fin m → A) (hx : ∀ i, x i ∈ 𝒜 1)
    (hgen : Algebra.adjoin ℂ (Set.range x) = ⊤) :
    ∃! P : Polynomial ℚ, (P = 0 ∨ P.natDegree ≤ m - 1) ∧
      ∃ N : ℕ, ∀ n > N, (Module.finrank ℂ (𝒜 n) : ℚ) = P.eval (n : ℚ) :=
  ANNS.ChapterI.corollary_5_17 𝒜 x hx hgen

-- The quadratic piece of the three-variable power-series ring has six monomials.
example : Module.finrank ℂ (ANNS.AssociatedGraded.Piece
    (ANNS.FormalPowerSeries.variablesIdeal (Fin 3) ℂ) 2) = 6 := by
  convert ANNS.ChapterI.example_5_18_piece_dimension 3 2 (by omega) using 1
  decide

example : ANNS.FormalPowerSeries.gradedHilbertSeries ℂ 3 *
    (1 - PowerSeries.X) ^ 3 = 1 :=
  ANNS.FormalPowerSeries.gradedHilbertSeries_mul ℂ 3 (by omega)

example (n : ℕ) : ringKrullDim (MvPowerSeries (Fin n) ℂ) = n :=
  ANNS.ChapterI.example_5_18_dimension n

example : ANNS.FormalPowerSeries.coordinateIdeal ℂ 3 1 <
    ANNS.FormalPowerSeries.coordinateIdeal ℂ 3 2 :=
  ANNS.FormalPowerSeries.coordinateIdeal_lt_succ ℂ 3 1 (by omega)
