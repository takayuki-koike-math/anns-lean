module

public import ANNS.ChapterII.DerivedFunctorBasics

/-! # ANNS II.3.47(iii). Splicing exact pairs into an injective resolution -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ANNS.ChapterII

universe u v

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

variable {X A B D E : C}

theorem exact_post {f : A ⟶ B} {g : B ⟶ D} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) (i : D ⟶ E) [Mono i] :
    (ShortComplex.mk f (g ≫ i) (by rw [← Category.assoc, w, zero_comp])).Exact := by
  let φ : ShortComplex.mk f g w ⟶ ShortComplex.mk f (g ≫ i)
      (by rw [← Category.assoc, w, zero_comp]) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := i }
  have : Epi φ.τ₁ := inferInstanceAs (Epi (𝟙 A))
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono i)
  exact (exact_iff_of_epi_of_isIso_of_mono φ).mp h

theorem exact_pre {f : A ⟶ B} {g : B ⟶ D} {w : f ≫ g = 0}
    (h : (ShortComplex.mk f g w).Exact) (p : X ⟶ A) [Epi p] :
    (ShortComplex.mk (p ≫ f) g (by rw [Category.assoc, w, comp_zero])).Exact := by
  let φ : ShortComplex.mk (p ≫ f) g (by rw [Category.assoc,w,comp_zero]) ⟶
      ShortComplex.mk f g w :=
    { τ₁ := p, τ₂ := 𝟙 _, τ₃ := 𝟙 _ }
  have : Epi φ.τ₁ := inferInstanceAs (Epi p)
  have : IsIso φ.τ₂ := inferInstanceAs (IsIso (𝟙 B))
  have : Mono φ.τ₃ := inferInstanceAs (Mono (𝟙 D))
  exact (exact_iff_of_epi_of_isIso_of_mono φ).mpr h

/-- The augmented cochain criterion including degree zero. -/
def resolutionOfExact (K : CochainComplex C ℕ) (i : A ⟶ K.X 0)
    (hi : Mono i) (h : i ≫ K.d 0 1 = 0) (h0 : (ShortComplex.mk i _ h).Exact)
    (hs : ∀ n : ℕ, K.ExactAt (n+1)) (hI : ∀ n, Injective (K.X n)) :
    InjectiveResolution A where
  cocomplex := K
  injective := hI
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨i,h⟩
  quasiIso := ⟨fun n ↦ by
    cases n with
    | zero =>
      rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso ?_).2 ⟨h0,hi⟩
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      all_goals first | rfl | exact K.shape 0 0 (by simp)
    | succ n =>
      rw [quasiIsoAt_iff_exactAt]
      · exact hs n
      · apply CochainComplex.exactAt_succ_single_obj⟩

end Horseshoe

end ANNS.ChapterII
