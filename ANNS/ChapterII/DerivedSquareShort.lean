module

public import ANNS.ChapterII.DerivedSquareComplex

/-! # ANNS II.3.49, II.3.74. Exactness on diagrams of short complexes. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII.DerivedSquare

universe c b d e hc hb hd he

open HomologicalComplex ResolutionCycles ResolutionSign
variable {C : Type c} [Category.{hc} C] [Abelian C]
    {B : Type b} [Category.{hb} B] [Abelian B]
    {D : Type d} [Category.{hd} D] [Abelian D]
    {E : Type e} [Category.{he} E] [Abelian E]

open CategoryTheory.ShortComplex
local instance proj1 : (π₁ : ShortComplex B ⥤ B).Additive := remark_3_39_left _
local instance proj2 : (π₂ : ShortComplex B ⥤ B).Additive := remark_3_39_left _
local instance proj3 : (π₃ : ShortComplex B ⥤ B).Additive := remark_3_39_left _

theorem zero_of_components (T : ShortComplex B) (h₁ : IsZero T.X₁) (h₂ : IsZero T.X₂)
    (h₃ : IsZero T.X₃) : IsZero T := by
  apply (IsZero.iff_id_eq_zero T).mpr
  exact ShortComplex.hom_ext _ _ (h₁.eq_of_src _ _) (h₂.eq_of_src _ _) (h₃.eq_of_src _ _)

theorem exact_of_components (T : ShortComplex (ShortComplex B))
    (h₁ : (T.map π₁).Exact) (h₂ : (T.map π₂).Exact) (h₃ : (T.map π₃).Exact) : T.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology] at *
  exact zero_of_components _ (h₁.of_iso (T.mapHomologyIso π₁).symm)
    (h₂.of_iso (T.mapHomologyIso π₂).symm) (h₃.of_iso (T.mapHomologyIso π₃).symm)

theorem short_of_components (T : ShortComplex (ShortComplex B))
    (h₁ : (T.map π₁).ShortExact) (h₂ : (T.map π₂).ShortExact)
    (h₃ : (T.map π₃).ShortExact) : T.ShortExact where
  exact := exact_of_components _ h₁.exact h₂.exact h₃.exact
  mono_f := by
    have h1 : Mono T.f.τ₁ := h₁.mono_f
    have h2 : Mono T.f.τ₂ := h₂.mono_f
    have h3 : Mono T.f.τ₃ := h₃.mono_f
    constructor
    intro Z a b e
    exact ShortComplex.hom_ext _ _ ((cancel_mono T.f.τ₁).mp (congrArg ShortComplex.Hom.τ₁ e))
      ((cancel_mono T.f.τ₂).mp (congrArg ShortComplex.Hom.τ₂ e))
      ((cancel_mono T.f.τ₃).mp (congrArg ShortComplex.Hom.τ₃ e))
  epi_g := by
    have h1 : Epi T.g.τ₁ := h₁.epi_g
    have h2 : Epi T.g.τ₂ := h₂.epi_g
    have h3 : Epi T.g.τ₃ := h₃.epi_g
    constructor
    intro Z a b e
    exact ShortComplex.hom_ext _ _ ((cancel_epi T.g.τ₁).mp (congrArg ShortComplex.Hom.τ₁ e))
      ((cancel_epi T.g.τ₂).mp (congrArg ShortComplex.Hom.τ₂ e))
      ((cancel_epi T.g.τ₃).mp (congrArg ShortComplex.Hom.τ₃ e))

variable (A : C ⥤ B) [A.Additive]

theorem short_additive : A.mapShortComplex.Additive where
  map_add := by
    intro X Y f g
    exact ShortComplex.hom_ext _ _ A.map_add A.map_add A.map_add

attribute [local instance] short_additive

theorem short_exact [PreservesFiniteLimits A] [PreservesFiniteColimits A] :
    ExactFunctor A.mapShortComplex := by
  apply (definition_3_38 _).mpr
  intro T h
  have hc := short_of_components (T.map A.mapShortComplex)
    ((h.map_of_exact π₁).map_of_exact A)
    ((h.map_of_exact π₂).map_of_exact A)
    ((h.map_of_exact π₃).map_of_exact A)
  exact ⟨(exactImage_iff _ _).mpr hc.exact, hc.mono_f, hc.epi_g⟩

end ANNS.ChapterII.DerivedSquare
