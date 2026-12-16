module

public import ANNS.ChapterII.SupportChangeFunctor
public import ANNS.ChapterII.AcyclicSupports
public import ANNS.ChapterII.DerivedSquareAfter
public import ANNS.ChapterII.FineRestriction
public import ANNS.ChapterII.UnderlyingGlobal
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! # ANNS II.3.66, II.3.69–73. Restriction along an arbitrary map of sheaves of rings. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Restriction

universe u
variable {X : TopCat.{u}} {R S T : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : R ⟶ S) (Φ : Supports X)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

abbrev change : SheafOfModules.{u} S ⥤ SheafOfModules.{u} R :=
  SheafOfModules.restrictScalars α

abbrev scalars (U : Opens X) := ModuleCat.restrictScalars.{u} (α.hom.app (op U)).hom

instance additive : (change α).Additive where
  map_add := by intro M N f g; rfl

theorem forget : change α ⋙ toTopSheaf R = toTopSheaf S := rfl

theorem left : PreservesFiniteLimits (change α) := by
  let : PreservesFiniteLimits (change α ⋙ toTopSheaf R) :=
    (inferInstance : PreservesFiniteLimits (toTopSheaf S))
  exact preservesFiniteLimits_of_reflects_of_preserves (change α) (toTopSheaf R)

theorem right : PreservesFiniteColimits (change α) := by
  let : PreservesFiniteColimits (change α ⋙ toTopSheaf R) :=
    (inferInstance : PreservesFiniteColimits (toTopSheaf S))
  exact preservesFiniteColimits_of_reflects_of_preserves (change α) (toTopSheaf R)

theorem flabby (M : SheafOfModules.{u} S) (h : IsFlabby S M) :
    IsFlabby R ((change α).obj M) := h

theorem flabby_iff (M : SheafOfModules.{u} S) :
    IsFlabby R ((change α).obj M) ↔ IsFlabby S M := Iff.rfl

theorem support (M : SheafOfModules.{u} S) (s : Sec S M ⊤) :
    supp R (F := (change α).obj M) s = supp S s := rfl

def sections : gamma S Φ ⋙ scalars α ⊤ ≅ change α ⋙ gamma R Φ :=
  Iso.refl _

theorem acyclic (I : SheafOfModules.{u} S) (_ : Injective I) :
    definition_3_48 (gamma R Φ) ((change α).obj I) :=
  proposition_3_70_i R Φ (flabby α I (injective_isFlabby S I))

end ANNS.ChapterII.SheafModules.Restriction
