module

public import ANNS.ChapterII.Adjunctions
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! # ANNS II.3.36: adjunctions preserve the actual universal cones and cocones -/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace ANNS.ChapterII

universe u v uC vC uD vD
variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R)
    {I : Type u} [Category.{v} I]

def proposition_3_36_i_cocone {F : I ⥤ C} {c : Cocone F} (hc : IsColimit c) :
    IsColimit (L.mapCocone c) := by
  letI := a.leftAdjoint_preservesColimits
  exact isColimitOfPreserves L hc

def proposition_3_36_ii_cone {F : I ⥤ D} {c : Cone F} (hc : IsLimit c) :
    IsLimit (R.mapCone c) := by
  letI := a.rightAdjoint_preservesLimits
  exact isLimitOfPreserves R hc

def proposition_3_36_i_iso (F : I ⥤ C) [HasColimit F] :
    letI := a.leftAdjoint_preservesColimits
    L.obj (colimit F) ≅ colimit (F ⋙ L) := by
  letI := a.leftAdjoint_preservesColimits
  exact preservesColimitIso L F

def proposition_3_36_ii_iso (F : I ⥤ D) [HasLimit F] :
    letI := a.rightAdjoint_preservesLimits
    R.obj (limit F) ≅ limit (F ⋙ R) := by
  letI := a.rightAdjoint_preservesLimits
  exact preservesLimitIso R F

theorem proposition_3_36_i_inclusion {F : I ⥤ C} (c : Cocone F) (i : I) :
    (L.mapCocone c).ι.app i = L.map (c.ι.app i) := rfl

theorem proposition_3_36_ii_projection {F : I ⥤ D} (c : Cone F) (i : I) :
    (R.mapCone c).π.app i = R.map (c.π.app i) := rfl

end ANNS.ChapterII
