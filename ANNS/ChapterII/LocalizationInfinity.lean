module

public import ANNS.ChapterII.LocalizationShrink

/-! # ANNS II.3.71–72. Intrinsic cohomology of the complements and its module-valued filtered colimit. -/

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

def diagram (q : ℕ) : Compacts X ⥤ ModuleCat.{u} (OpenDerived.ringOf R) where
  obj C := (intrinsic R (outside C) q).obj F
  map i := (restrict R (reverse i) q).app F
  map_id C := by
    have e : restrict R (reverse (𝟙 C)) q = 𝟙 _ := by
      apply (cancel_epi (localIso R (outside C) q).hom).mp
      simp only [OpenDerived.restrict,Iso.hom_inv_id_assoc,Category.comp_id]
      rw [show OpenDerived.resH R (reverse (𝟙 C)) q = 𝟙 _ from
        OpenDerived.resH_id R (outside C) q,Category.id_comp]
    exact congrArg (fun f ↦ NatTrans.app f F) e
  map_comp i j := congrArg (fun f ↦ NatTrans.app f F)
    (restrict_comp R (reverse i) (reverse j) q).symm

abbrev atInfinity (q : ℕ) := colimit (diagram R F q)

abbrev leg (C : Compacts X) (q : ℕ) :
    (intrinsic R (outside C) q).obj F ⟶ atInfinity R F q := colimit.ι (diagram R F q) C

theorem leg_comp {C D : Compacts X} (i : C ⟶ D) (q : ℕ) :
    (restrict R (reverse i) q).app F ≫ leg R F D q = leg R F C q :=
  colimit.w (diagram R F q) i

def restrictionAtInfinity (q : ℕ) :
    (sheafCohomology X R ⊤ q).obj F ⟶ atInfinity R F q :=
  (restrictGlobal R (outside ⊥) q).app F ≫ leg R F ⊥ q

theorem restriction_eq (C : Compacts X) (q : ℕ) :
    restrictionAtInfinity R F q = (restrictGlobal R (outside C) q).app F ≫ leg R F C q := by
  rw [restrictionAtInfinity,← leg_comp R F (homOfLE (bot_le : (⊥ : Compacts X) ≤ C)),
    ← Category.assoc,← NatTrans.comp_app,restrictGlobal_comp]

def fromStage (C : Compacts X) (q : ℕ) :
    (intrinsic R (outside C) q).obj F ⟶ (compactCohomology R (q+1)).obj F :=
  boundary R (outside C) F q ≫ (enlargeH R (compact_supports C) (q+1)).app F

theorem fromStage_comp {C D : Compacts X} (i : C ⟶ D) (q : ℕ) :
    (restrict R (reverse i) q).app F ≫ fromStage R F D q = fromStage R F C q := by
  rw [fromStage,fromStage,← Category.assoc,← boundary_shrink,Category.assoc,
    ← NatTrans.comp_app,enlargeH_comp]

def cocone (q : ℕ) : Cocone (diagram R F q) where
  pt := (compactCohomology R (q+1)).obj F
  ι := { app := fun C ↦ fromStage R F C q
         naturality := by
           intro C D f
           exact (fromStage_comp R F f q).trans (Category.comp_id _).symm }

def connecting (q : ℕ) : atInfinity R F q ⟶ (compactCohomology R (q+1)).obj F :=
  colimit.desc (diagram R F q) (cocone R F q)

theorem leg_boundary (C : Compacts X) (q : ℕ) :
    leg R F C q ≫ connecting R F q =
      boundary R (outside C) F q ≫ (enlargeH R (compact_supports C) (q+1)).app F :=
  colimit.ι_desc (cocone R F q) C

end ANNS.ChapterII.SheafModules.Localization
