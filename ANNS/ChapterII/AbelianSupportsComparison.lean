module

public import ANNS.ChapterII.AbelianSupportsAcyclic

/-! # ANNS II.3.66, II.3.69–73. Underlying abelian cohomology and the module version agree in all degrees. -/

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
variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

def supported_sections : gamma R Φ ⋙ under R ⊤ ≅ toTopSheaf R ⋙ Γ Φ :=
  Iso.refl _

theorem supported_acyclic (I : SheafOfModules.{u} R) (_ : Injective I) :
    definition_3_48 (Γ Φ) ((toTopSheaf R).obj I) := by
  have : TopCat.Sheaf.IsFlasque ((toTopSheaf R).obj I) := injective_isFlabby R I
  exact supported_flabby Φ _

def supported_comparison (q : ℕ) :
    cohomologyWithSupports R Φ q ⋙ under R ⊤ ≅ toTopSheaf R ⋙ H Φ q :=
  DerivedSquare.side (toTopSheaf R) (under R ⊤) (supported_sections Φ R) (supported_acyclic Φ R) q

theorem supported_acyclic_iff (M : SheafOfModules.{u} R) :
    definition_3_48 (Γ Φ) ((toTopSheaf R).obj M) ↔ definition_3_48 (gamma R Φ) M :=
  DerivedSquare.side_acyclic_iff (toTopSheaf R) (under R ⊤)
    (supported_sections Φ R) (supported_acyclic Φ R) M

def ordinary_sections (U : Opens X) : SheafOfModules.evaluation R (op U) ⋙ under R U ≅ toTopSheaf R ⋙ evaluate U :=
  Iso.refl _

theorem ordinary_acyclic (U : Opens X) (I : SheafOfModules.{u} R) (_ : Injective I) :
    definition_3_48 (evaluate U) ((toTopSheaf R).obj I) := by
  have : TopCat.Sheaf.IsFlasque ((toTopSheaf R).obj I) := injective_isFlabby R I
  exact ordinary_flabby U _

def ordinary_comparison (U : Opens X) (q : ℕ) :
    sheafCohomology X R U q ⋙ under R U ≅ toTopSheaf R ⋙ ordinary U q :=
  DerivedSquare.side (toTopSheaf R) (under R U) (ordinary_sections R U) (ordinary_acyclic R U) q

theorem ordinary_acyclic_iff (U : Opens X) (M : SheafOfModules.{u} R) :
    definition_3_48 (evaluate U) ((toTopSheaf R).obj M) ↔ definition_3_48 (SheafOfModules.evaluation R (op U)) M :=
  DerivedSquare.side_acyclic_iff (toTopSheaf R) (under R U)
    (ordinary_sections R U) (ordinary_acyclic R U) M

end ANNS.ChapterII.SheafModules.AbelianSupports
