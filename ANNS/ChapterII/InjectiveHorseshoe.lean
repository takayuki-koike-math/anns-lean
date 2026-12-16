module

public import ANNS.ChapterII.InjectiveHorseshoeStep
public import ANNS.ChapterII.SpliceResolution

/-! # ANNS II.3.47(iii). A resolution by split sequences in every degree -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ANNS.ChapterII

universe u v

namespace Horseshoe

variable {C : Type u} [Category.{v} C] [Abelian C]

variable [EnoughInjectives C] (S : Row C)

def differential (n : ℕ) : term S n ⟶ term S (n+1) :=
  cokernel.π (inclusion (rows S n)) ≫ inclusion (rows S (n+1))

theorem square_zero (n : ℕ) : differential S n ≫ differential S (n+1) = 0 := by
  unfold differential
  erw [Category.assoc,cokernel.condition_assoc,zero_comp,comp_zero]

def complex : CochainComplex (ShortComplex C) ℕ :=
  CochainComplex.of (term S) (differential S) (square_zero S)

theorem complex_d (n : ℕ) : (complex S).d n (n+1) = differential S n :=
  CochainComplex.of_d _ _ _

theorem next_exact (n : ℕ) :
    (ShortComplex.mk (inclusion (rows S n)) (differential S n)
      ((cokernel.condition_assoc (inclusion (rows S n)) (inclusion (rows S (n+1)))).trans
        (zero_comp))).Exact :=
  @exact_post _ _ _ _ _ _ _ _ _ _ (exact_cokernel (inclusion (rows S n)))
    (inclusion (rows S (n+1))) (inclusion_mono _)

theorem complex_exact (n : ℕ) : (complex S).ExactAt (n+1) := by
  rw [HomologicalComplex.exactAt_iff' _ n (n+1) (n+1+1) (by simp) (by simp)]
  simp only [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor', complex_d]
  exact @exact_pre _ _ _ _ _ _ _ _ _ _ (next_exact S (n+1)) (cokernel.π (inclusion (rows S n)))
    (inferInstanceAs (Epi (cokernel.π (inclusion (rows S n)))))

theorem augmentation : inclusion S ≫ (complex S).d 0 1 = 0 := by
  rw [complex_d]
  exact (cokernel.condition_assoc (inclusion S) (inclusion (rows S 1))).trans zero_comp

theorem augmentation_exact :
    (ShortComplex.mk (inclusion S) _ (augmentation S)).Exact := by
  have hh : ∀ (g : term S 0 ⟶ term S 1), g = differential S 0 →
      ∀ hg, (ShortComplex.mk (inclusion (rows S 0)) g hg).Exact := by
    rintro g rfl _
    exact next_exact S 0
  exact hh _ (complex_d S 0) _

def resolution : InjectiveResolution S.val :=
  resolutionOfExact (complex S) (inclusion S) (inclusion_mono S) (augmentation S)
    (augmentation_exact S) (complex_exact S) (term_injective S)

end Horseshoe

end ANNS.ChapterII
