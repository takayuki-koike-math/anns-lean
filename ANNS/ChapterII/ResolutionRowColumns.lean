module

public import ANNS.ChapterII.DerivedSquareLift

/-! # ANNS II.3.47, II.3.49, II.3.80. Treat three compatible resolutions as a single resolution of a short complex. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.ResolutionRow

universe u v w z

open HomologicalComplex ResolutionCycles ResolutionSign ShortComplex Horseshoe
attribute [local instance] DerivedSquare.proj1 DerivedSquare.proj2 DerivedSquare.proj3
variable {C : Type u} [Category.{v} C] [Abelian C]
    {D : Type w} [Category.{z} D] [Abelian D]
    {S : ShortComplex C} {K : ShortComplex (CochainComplex C ℕ)}

/-- No exactness between the three terms in any fixed degree is required. -/
def columns (K : ShortComplex (CochainComplex C ℕ)) : CochainComplex (ShortComplex C) ℕ where
  X n := K.map (eval C (ComplexShape.up ℕ) n)
  d i j := ShortComplex.homMk (K.X₁.d i j) (K.X₂.d i j) (K.X₃.d i j)
    (K.f.comm i j).symm (K.g.comm i j).symm
  shape _ _ h := ShortComplex.hom_ext _ _ (K.X₁.shape _ _ h) (K.X₂.shape _ _ h) (K.X₃.shape _ _ h)
  d_comp_d' i j k _ _ := ShortComplex.hom_ext _ _ (K.X₁.d_comp_d i j k)
    (K.X₂.d_comp_d i j k) (K.X₃.d_comp_d i j k)

theorem columns_exact (q : ℕ) (h₁ : K.X₁.ExactAt q) (h₂ : K.X₂.ExactAt q)
    (h₃ : K.X₃.ExactAt q) : (columns K).ExactAt q :=
  DerivedSquare.exact_of_components ((columns K).sc q) h₁ h₂ h₃

theorem columns_mono (a : S ⟶ (columns K).X 0)
    (h₁ : Mono a.τ₁) (h₂ : Mono a.τ₂) (h₃ : Mono a.τ₃) : Mono a := by
  constructor
  intro T b c e
  exact ShortComplex.hom_ext _ _ ((cancel_mono a.τ₁).mp (congrArg ShortComplex.Hom.τ₁ e))
    ((cancel_mono a.τ₂).mp (congrArg ShortComplex.Hom.τ₂ e))
    ((cancel_mono a.τ₃).mp (congrArg ShortComplex.Hom.τ₃ e))

theorem columns_first (a : S ⟶ (columns K).X 0)
    (h₁ : ExactPair a.τ₁ (K.X₁.d 0 1)) (h₂ : ExactPair a.τ₂ (K.X₂.d 0 1))
    (h₃ : ExactPair a.τ₃ (K.X₃.d 0 1)) : ExactPair a ((columns K).d 0 1) :=
  ⟨ShortComplex.hom_ext _ _ h₁.choose h₂.choose h₃.choose,
    DerivedSquare.exact_of_components _ h₁.choose_spec h₂.choose_spec h₃.choose_spec⟩

end ANNS.ChapterII.ResolutionRow
