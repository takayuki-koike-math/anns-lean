module

public import ANNS.ChapterII.FilteredCohomology
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers

/-! # ANNS II.3.45. Existence and pointwise computation of limits -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u v w

variable {I : Type u} [SmallCategory I] {R : Type u} [Ring R]

theorem remark_3_45_modules (M : I ⥤ ModuleCat.{u} R) :
    HasLimit M ∧ HasColimit M := ⟨inferInstance,inferInstance⟩

variable (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ)

theorem remark_3_45_complex : HasLimit K ∧ HasColimit K :=
  ⟨inferInstance,inferInstance⟩

def remark_3_45_eval_limit (q : ℤ) :
    (limit K).X q ≅ limit (K ⋙ example_3_10_eval R q) :=
  preservesLimitIso (example_3_10_eval R q) K

def remark_3_45_eval_colimit (q : ℤ) :
    (colimit K).X q ≅ colimit (K ⋙ example_3_10_eval R q) :=
  preservesColimitIso (example_3_10_eval R q) K

variable (C : Type v) [Category.{w} C] [Abelian C]

theorem remark_3_45_finite : HasFiniteLimits C ∧ HasFiniteColimits C :=
  ⟨inferInstance,inferInstance⟩

theorem remark_3_45_AB3star [HasProducts.{u} C] : HasLimitsOfSize.{u,u} C :=
  has_limits_of_hasEqualizers_and_products

theorem remark_3_45_AB3 [HasCoproducts.{u} C] : HasColimitsOfSize.{u,u} C :=
  has_colimits_of_hasCoequalizers_and_coproducts

end ANNS.ChapterII
