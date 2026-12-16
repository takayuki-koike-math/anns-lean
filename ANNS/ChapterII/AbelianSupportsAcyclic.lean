module

public import ANNS.ChapterII.AbelianSupportsSections

/-! # ANNS II.3.66, II.3.69–73. Flasque abelian sheaves are acyclic for all families, with no separation hypotheses. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.AbelianSupports

universe u
open FunctionRegularity ConstantRing
open OrderedCech (AbSheaf)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69 OrderedCech.Comparison.enough
variable {X : TopCat.{u}} (Φ : Supports X)

theorem supported_injective (I : AbSheaf X) (_ : Injective I) :
    definition_3_48 (gamma (Z X) Φ) ((restore X).obj I) :=
  proposition_3_70_i (Z X) Φ (Underlying.injective_flasque I)

def supported_restore (q : ℕ) :
    H Φ q ≅ restore X ⋙ cohomologyWithSupports (Z X) Φ q ⋙ under (Z X) ⊤ :=
  DerivedSquare.derived (restore X) (under (Z X) ⊤) (F := Γ Φ)
    (G := gamma (Z X) Φ) (Iso.refl _) (supported_injective Φ) q

theorem supported_flabby (F : AbSheaf X) [h : TopCat.Sheaf.IsFlasque F] :
    definition_3_48 (Γ Φ) F := by
  have hv : definition_3_48 (gamma (Z X) Φ) ((restore X).obj F) := proposition_3_70_i (Z X) Φ h
  intro q hq
  exact ((under (Z X) ⊤).map_isZero (hv q hq)).of_iso ((supported_restore Φ q).app F)

theorem ordinary_injective (U : Opens X) (I : AbSheaf X) (_ : Injective I) :
    definition_3_48 (SheafOfModules.evaluation (Z X) (op U)) ((restore X).obj I) :=
  flabby_acyclic (Z X) U (Underlying.injective_flasque I)

def ordinary_restore (U : Opens X) (q : ℕ) :
    ordinary U q ≅ restore X ⋙ sheafCohomology X (Z X) U q ⋙ under (Z X) U :=
  DerivedSquare.derived (restore X) (under (Z X) U) (F := evaluate U)
    (G := SheafOfModules.evaluation (Z X) (op U)) (Iso.refl _) (ordinary_injective U) q

theorem ordinary_flabby (U : Opens X) (F : AbSheaf X) [h : TopCat.Sheaf.IsFlasque F] :
    definition_3_48 (evaluate U) F := by
  have hv : definition_3_48 (SheafOfModules.evaluation (Z X) (op U)) ((restore X).obj F) := flabby_acyclic (Z X) U h
  intro q hq
  exact ((under (Z X) U).map_isZero (hv q hq)).of_iso ((ordinary_restore U q).app F)

end ANNS.ChapterII.SheafModules.AbelianSupports
