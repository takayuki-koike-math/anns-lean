module

public import ANNS.ChapterII.LocalizationCriteria

/-! # ANNS II.3.71–72. Cohomology groups with support in individual compact sets. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.Localization

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X) (F : SheafOfModules.{u} R) {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable [T2Space X]
open CompactSequence (outside reverse limitGroup cohomologyDiagram)
open OpenDerived (restrict restrict_comp restrictGlobal_comp)

abbrev HK (C : Compacts X) (q : ℕ) := (cohomologyWithSupports R (off (outside C)) q).obj F

abbrev changeK {C L : Compacts X} (i : C ⟶ L) (q : ℕ) :
    HK R F C q ⟶ HK R F L q :=
  (enlargeH R (off_subset (reverse i)) q).app F

abbrev toCompact (C : Compacts X) (q : ℕ) :
    HK R F C q ⟶ (compactCohomology R q).obj F :=
  (enlargeH R (compact_supports C) q).app F

theorem changeK_comp {C D L : Compacts X} (i : C ⟶ D) (j : D ⟶ L) (q : ℕ) :
    changeK R F i q ≫ changeK R F j q = changeK R F (i ≫ j) q :=
  congrArg (fun f ↦ NatTrans.app f F) (enlargeH_comp R (off_subset (reverse i))
    (off_subset (reverse j)) q)

theorem changeK_toCompact {C L : Compacts X} (i : C ⟶ L) (q : ℕ) :
    changeK R F i q ≫ toCompact R F L q = toCompact R F C q :=
  congrArg (fun f ↦ NatTrans.app f F) (enlargeH_comp R (off_subset (reverse i))
    (compact_supports L) q)

theorem toCompact_discard (C : Compacts X) (q : ℕ) :
    toCompact R F C q ≫ (discardH R (Supports.compact X) q).app F =
      (discardH R (off (outside C)) q).app F :=
  congrArg (fun f ↦ NatTrans.app f F) (enlargeH_discard R (compact_supports C) q)

def compactDiagram (q : ℕ) : Compacts X ⥤ ModuleCat.{u} (OpenDerived.ringOf R) where
  obj C := HK R F C q
  map i := changeK R F i q
  map_id C := congrArg (fun f ↦ NatTrans.app f F) (enlargeH_id R (off (outside C)) q)
  map_comp i j := (changeK_comp R F i j q).symm

def compactCocone (q : ℕ) : Cocone (compactDiagram R F q) where
  pt := (compactCohomology R q).obj F
  ι := { app C := toCompact R F C q
         naturality := fun _ _ i ↦ (changeK_toCompact R F i q).trans (Category.comp_id _).symm }

end ANNS.ChapterII.SheafModules.Localization
