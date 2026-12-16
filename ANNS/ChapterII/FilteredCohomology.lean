module

public import ANNS.ChapterII.ExactDiagramLimits
public import ANNS.ChapterII.CochainFunctors
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HomologyFunctorAccessible
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! # ANNS II.3.44. The canonical filtered-colimit comparison on cohomology -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace ANNS.ChapterII

universe u

variable {I : Type u} [SmallCategory I] [IsFiltered I] {R : Type u} [Ring R]

theorem cohomology_preserves_filtered (I : Type u) [SmallCategory I] [IsFiltered I]
    (R : Type u) [Ring R] (q : ℤ) : PreservesColimitsOfShape I (example_3_7.{u,u} R q) :=
  inferInstanceAs (PreservesColimitsOfShape I
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} R) (ComplexShape.up ℤ) q ⋙
      ShortComplex.homologyFunctor (ModuleCat.{u} R)))

attribute [local instance] cohomology_preserves_filtered

variable (K : I ⥤ CochainComplex (ModuleCat.{u} R) ℤ) (q : ℤ)

def corollary_3_44 :
    colimit (K ⋙ example_3_7 R q) ≅ (colimit K).homology q :=
  (preservesColimitIso (example_3_7 R q) K).symm

theorem corollary_3_44_ι (i : I) :
    colimit.ι (K ⋙ example_3_7 R q) i ≫ (corollary_3_44 K q).hom =
      HomologicalComplex.homologyMap (colimit.ι K i) q :=
  ι_preservesColimitIso_inv (example_3_7 R q) K i

theorem corollary_3_44_canonical (f : colimit (K ⋙ example_3_7 R q) ⟶ (colimit K).homology q)
    (h : ∀ i, colimit.ι (K ⋙ example_3_7 R q) i ≫ f =
      HomologicalComplex.homologyMap (colimit.ι K i) q) : IsIso f := by
  have he : f = (corollary_3_44 K q).hom :=
    colimit.hom_ext fun i ↦ (h i).trans (corollary_3_44_ι K q i).symm
  rw [he]
  infer_instance

end ANNS.ChapterII
