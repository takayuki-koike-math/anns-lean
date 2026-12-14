module

public import Mathlib.CategoryTheory.Limits.Fubini
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit

/-! # ANNS II.3.34--35: interchanging limits and colimits -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace ANNS.ChapterII

universe v₁ v₂ v u₁ u₂ u

section Fubini

variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]
variable {C : Type u} [Category.{v} C] (F : I × J ⥤ C)

/-- ANNS II.3.34: the product limit is the iterated limit. -/
noncomputable def proposition_3_34_limit [HasLimitsOfShape J C]
    [HasLimit (curry.obj F ⋙ lim)] :
    limit F ≅ limit (curry.obj F ⋙ lim) :=
  limitIsoLimitCurryCompLim F

/-- ANNS II.3.34: limits may be taken in either order. -/
noncomputable def proposition_3_34_limit_swap
    [HasLimitsOfShape I C] [HasLimitsOfShape J C] :
    limit (curry.obj (CategoryTheory.Prod.swap J I ⋙ F) ⋙ lim) ≅ limit (curry.obj F ⋙ lim) :=
  limitCurrySwapCompLimIsoLimitCurryCompLim F

/-- ANNS II.3.34: the product colimit is the iterated colimit. -/
noncomputable def proposition_3_34_colimit [HasColimitsOfShape J C]
    [HasColimit (curry.obj F ⋙ colim)] :
    colimit F ≅ colimit (curry.obj F ⋙ colim) :=
  colimitIsoColimitCurryCompColim F

/-- ANNS II.3.34: colimits may be taken in either order. -/
noncomputable def proposition_3_34_colimit_swap
    [HasColimitsOfShape I C] [HasColimitsOfShape J C] :
    colimit (curry.obj (CategoryTheory.Prod.swap J I ⋙ F) ⋙ colim) ≅ colimit (curry.obj F ⋙ colim) :=
  colimitCurrySwapCompColimIsoColimitCurryCompColim F

end Fubini

section DiagramSpecificFubini

variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]
variable {C : Type u} [Category.{v} C] (F : I ⥤ J ⥤ C)

/-- Chosen row limits, requiring only the limits of the rows of this diagram. -/
noncomputable def rowLimitCones [∀ i, HasLimit (F.obj i)] : DiagramOfCones F where
  obj i := limit.cone (F.obj i)
  map f := { hom := limMap (F.map f) }
  id i := by apply limit.hom_ext; intro j; simp
  comp f g := by apply limit.hom_ext; intro j; simp

/-- Chosen row colimits, requiring only the colimits of the rows of this diagram. -/
noncomputable def rowColimitCocones [∀ i, HasColimit (F.obj i)] : DiagramOfCocones F where
  obj i := colimit.cocone (F.obj i)
  map f := { hom := colimMap (F.map f) }
  id i := by apply colimit.hom_ext; intro j; simp
  comp f g := by apply colimit.hom_ext; intro j; simp

/-- ANNS II.3.34 with exactly diagram-specific existence hypotheses.
`D` chooses compatible limit cones for the rows; its cone-point functor is the
inner-limit diagram. No limits of unrelated diagrams in `C` are assumed. -/
noncomputable def proposition_3_34_limit_cones (D : DiagramOfCones F)
    (hD : ∀ i, IsLimit (D.obj i)) [HasLimit (uncurry.obj F)]
    [HasLimit D.conePoints] : limit (uncurry.obj F) ≅ limit D.conePoints :=
  IsLimit.conePointUniqueUpToIso
    (coneOfConeUncurryIsLimit hD (limit.isLimit _)) (limit.isLimit _)

/-- The colimit form of ANNS II.3.34 with diagram-specific existence hypotheses. -/
noncomputable def proposition_3_34_colimit_cocones (D : DiagramOfCocones F)
    (hD : ∀ i, IsColimit (D.obj i)) [HasColimit (uncurry.obj F)]
    [HasColimit D.coconePoints] : colimit (uncurry.obj F) ≅ colimit D.coconePoints :=
  IsColimit.coconePointUniqueUpToIso
    (coconeOfCoconeUncurryIsColimit hD (colimit.isColimit _)) (colimit.isColimit _)

/-- ANNS II.3.34, using the canonical choices of row limits. -/
noncomputable def proposition_3_34_limit_rows [∀ i, HasLimit (F.obj i)]
    [HasLimit (uncurry.obj F)] [HasLimit (rowLimitCones F).conePoints] :
    limit (uncurry.obj F) ≅ limit (rowLimitCones F).conePoints :=
  proposition_3_34_limit_cones F (rowLimitCones F) (fun _ => limit.isLimit _)

/-- ANNS II.3.34, using the canonical choices of row colimits. -/
noncomputable def proposition_3_34_colimit_rows [∀ i, HasColimit (F.obj i)]
    [HasColimit (uncurry.obj F)] [HasColimit (rowColimitCocones F).coconePoints] :
    colimit (uncurry.obj F) ≅ colimit (rowColimitCocones F).coconePoints :=
  proposition_3_34_colimit_cocones F (rowColimitCocones F) (fun _ => colimit.isColimit _)

end DiagramSpecificFubini

section ProductDiagramFubini

variable {I : Type u₁} [Category.{v₁} I] {J : Type u₂} [Category.{v₂} J]
variable {C : Type u} [Category.{v} C] (F : I × J ⥤ C)

/-- The full diagram-specific product-to-iterated limit comparison of ANNS II.3.34. -/
noncomputable def proposition_3_34_limit_product
    [∀ i, HasLimit ((curry.obj F).obj i)] [HasLimit F]
    [HasLimit (rowLimitCones (curry.obj F)).conePoints] :
    limit F ≅ limit (rowLimitCones (curry.obj F)).conePoints := by
  let e : F ≅ uncurry.obj (curry.obj F) := currying.symm.unitIso.app F
  letI : HasLimit (uncurry.obj (curry.obj F)) := hasLimit_of_iso e
  exact HasLimit.isoOfNatIso e ≪≫ proposition_3_34_limit_rows (curry.obj F)

/-- The full diagram-specific product-to-iterated colimit comparison of ANNS II.3.34. -/
noncomputable def proposition_3_34_colimit_product
    [∀ i, HasColimit ((curry.obj F).obj i)] [HasColimit F]
    [HasColimit (rowColimitCocones (curry.obj F)).coconePoints] :
    colimit F ≅ colimit (rowColimitCocones (curry.obj F)).coconePoints := by
  let e : F ≅ uncurry.obj (curry.obj F) := currying.symm.unitIso.app F
  letI : HasColimit (uncurry.obj (curry.obj F)) := hasColimit_of_iso e.symm
  exact HasColimit.isoOfNatIso e ≪≫ proposition_3_34_colimit_rows (curry.obj F)

/-- Either order of limits, assuming only the limits displayed in ANNS II.3.34. -/
noncomputable def proposition_3_34_limit_orders
    [∀ i, HasLimit ((curry.obj F).obj i)]
    [∀ j, HasLimit ((curry.obj (CategoryTheory.Prod.swap J I ⋙ F)).obj j)]
    [HasLimit F]
    [HasLimit (rowLimitCones (curry.obj F)).conePoints]
    [HasLimit (rowLimitCones (curry.obj (CategoryTheory.Prod.swap J I ⋙ F))).conePoints] :
    limit (rowLimitCones (curry.obj F)).conePoints ≅
      limit (rowLimitCones (curry.obj (CategoryTheory.Prod.swap J I ⋙ F))).conePoints :=
  (proposition_3_34_limit_product F).symm ≪≫
    (HasLimit.isoOfEquivalence (CategoryTheory.Prod.braiding J I) (Iso.refl _)).symm ≪≫
      proposition_3_34_limit_product (CategoryTheory.Prod.swap J I ⋙ F)

/-- Either order of colimits, assuming only the colimits displayed in ANNS II.3.34. -/
noncomputable def proposition_3_34_colimit_orders
    [∀ i, HasColimit ((curry.obj F).obj i)]
    [∀ j, HasColimit ((curry.obj (CategoryTheory.Prod.swap J I ⋙ F)).obj j)]
    [HasColimit F]
    [HasColimit (rowColimitCocones (curry.obj F)).coconePoints]
    [HasColimit
      (rowColimitCocones (curry.obj (CategoryTheory.Prod.swap J I ⋙ F))).coconePoints] :
    colimit (rowColimitCocones (curry.obj F)).coconePoints ≅
      colimit (rowColimitCocones (curry.obj (CategoryTheory.Prod.swap J I ⋙ F))).coconePoints :=
  (proposition_3_34_colimit_product F).symm ≪≫
    (HasColimit.isoOfEquivalence (CategoryTheory.Prod.braiding J I) (Iso.refl _)).symm ≪≫
      proposition_3_34_colimit_product (CategoryTheory.Prod.swap J I ⋙ F)

end ProductDiagramFubini

/-- ANNS II.3.35: filtered colimits commute with finite limits in sets.
mathlib takes the finite category first, so the source functor is swapped. -/
theorem proposition_3_35 {I : Type v} [SmallCategory I] [IsFiltered I]
    {J : Type v} [SmallCategory J] [FinCategory J] (F : I × J ⥤ Type v) :
    Function.Bijective (colimitLimitToLimitColimit (CategoryTheory.Prod.swap J I ⋙ F)) :=
  ⟨colimitLimitToLimitColimit_injective _, colimitLimitToLimitColimit_surjective _⟩

end ANNS.ChapterII
