module

public import ANNS.ChapterII.Limits

/-! # Explicit normalization of the existing ANNS II.3.34 comparison

The existing diagram-specific Fubini isomorphisms are retained. These formulas
identify their maps on the original row projections and inclusions.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Limits Functor

namespace ANNS.ChapterII

variable {I J C : Type*} [Category* I] [Category* J] [Category* C]

theorem proposition_3_34_limit_rows_projection (F : I ⥤ J ⥤ C) [∀ i, HasLimit (F.obj i)]
    [HasLimit (uncurry.obj F)] [HasLimit (rowLimitCones F).conePoints] (i : I) (j : J) :
    (proposition_3_34_limit_rows F).hom ≫ limit.π (rowLimitCones F).conePoints i ≫
      limit.π (F.obj i) j = limit.π (uncurry.obj F) (i,j) := by
  rw [← Category.assoc]
  dsimp only [proposition_3_34_limit_rows, proposition_3_34_limit_cones]
  erw [IsLimit.conePointUniqueUpToIso_hom_comp]
  simp [coneOfConeUncurry, rowLimitCones]

theorem proposition_3_34_colimit_rows_inclusion (F : I ⥤ J ⥤ C) [∀ i, HasColimit (F.obj i)]
    [HasColimit (uncurry.obj F)] [HasColimit (rowColimitCocones F).coconePoints] (i : I) (j : J) :
    colimit.ι (uncurry.obj F) (i,j) ≫ (proposition_3_34_colimit_rows F).hom =
      colimit.ι (F.obj i) j ≫ colimit.ι (rowColimitCocones F).coconePoints i := by
  have h := IsColimit.comp_coconePointUniqueUpToIso_hom
    (coconeOfCoconeUncurryIsColimit (D := rowColimitCocones F)
      (fun k ↦ colimit.isColimit (F.obj k)) (colimit.isColimit (uncurry.obj F)))
    (colimit.isColimit (rowColimitCocones F).coconePoints) i
  have hj := congrArg (fun f ↦ colimit.ι (F.obj i) j ≫ f) h
  simpa [proposition_3_34_colimit_rows, proposition_3_34_colimit_cocones,
    coconeOfCoconeUncurry, rowColimitCocones] using hj

end ANNS.ChapterII
