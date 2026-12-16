import ANNS.ChapterIII.LocalAlgebra

open TopologicalSpace Polynomial Oka Oka.HolGerm
open ANNS.ChapterIII
open scoped ANNS.ChapterIII.HolStalk

-- No positive-dimension assumption is needed.
example (Ω : Opens (Fin 0 → ℂ)) (x : Ω) : IsNoetherianRing (HolStalk x) :=
  theorem_1_32 x

example {n : ℕ} (Ω : Opens (Fin n → ℂ)) (x : Ω) : UniqueFactorizationMonoid (HolStalk x) :=
  theorem_1_33 x

example {n : ℕ} (Ω : Opens (Fin n → ℂ)) (x : Ω) (a : HolStalk x) (ha : a ≠ 0)
    (hu : ¬IsUnit a) : ∃ f : Multiset (HolStalk x), (∀ b ∈ f, Irreducible b) ∧ f.prod = a ∧ f ≠ ∅ :=
  theorem_1_33_factors a ha hu

open ANNS.ChapterIII.Weierstrass
open scoped ANNS.ChapterIII.Weierstrass

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

-- The quotient by a unit has no remainder.
example (f g : HolGerm (V × ℂ)) (hf : IsUnit f) : ∃! q : HolGerm (V × ℂ), g = f * q := by
  have h := regular_zero_iff.mpr hf
  obtain ⟨⟨q,_⟩,he,_⟩ := theorem_1_28 h g
  have e : g = f * q := by simpa using he
  exact ⟨q,e,fun u hu ↦ mul_left_cancel₀ hf.ne_zero (hu.symm.trans e)⟩

-- For N = 0 the Weierstrass polynomial in the factorization equals one.
example (f : HolGerm (V × ℂ)) (hf : IsUnit f) :
    ∃ u : HolGerm (V × ℂ), IsUnit u ∧ f = u * polynomial (1 : Polynomial (HolGerm V)) := by
  obtain ⟨⟨u,p⟩,⟨hu,hp,e⟩,_⟩ := theorem_1_29 (regular_zero_iff.mpr hf)
  exact ⟨u,hu,by rw [← distinguished_zero_iff.mp hp];exact e⟩

example {N : ℕ} {P : Polynomial (HolGerm V)} (h : Distinguished P N) (j : Fin N) :
    powerBasis h j = classOf P (polynomial X) ^ (j : ℕ) :=
  powerBasis_apply h j

example : Module.Free (HolGerm V) (GermQuot ((X : Polynomial (HolGerm V)) ^ 2)) :=
  proposition_1_31_free (N := 2) ⟨monic_X_pow _,natDegree_X_pow _,by simp⟩

example : ¬ IsDomain (HolGerm ℂ ⧸ doublePoint) := double_point_not_domain
