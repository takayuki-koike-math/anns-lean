module

public import ANNS.ChapterII.LocalizationInfinity
public import Mathlib.Algebra.Category.ModuleCat.Colimits

/-! # ANNS II.3.71–72. The additive comparison commutes with every colimit leg and with both arrows. -/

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

def diagramIso (q : ℕ) :
    diagram R F q ⋙ underlying R ⊤ ≅ cohomologyDiagram R F q :=
  NatIso.ofComponents (fun C ↦ (out R (outside C) q).app F)
    (fun i ↦ OpenDerived.restrict_out R F (reverse i) q)

def forget (q : ℕ) :
    (underlying R ⊤).obj (atInfinity R F q) ≅ limitGroup R F q :=
  preservesColimitIso (underlying R ⊤) (diagram R F q) ≪≫ colim.mapIso (diagramIso R F q)

theorem leg_forget (C : Compacts X) (q : ℕ) :
    (underlying R ⊤).map (leg R F C q) ≫ (forget R F q).hom =
    (out R (outside C) q).hom.app F ≫ colimit.ι (cohomologyDiagram R F q) C := by
  rw [forget,Iso.trans_hom,CategoryTheory.Functor.mapIso_hom,← Category.assoc,leg,
    ι_preservesColimitIso_hom,colimit.ι_map]
  rfl

theorem restriction_forget (q : ℕ) :
    (underlying R ⊤).map (restrictionAtInfinity R F q) ≫ (forget R F q).hom =
    (outGlobal R q).hom.app F ≫ CompactSequence.restrictionAtInfinity R F q := by
  rw [restriction_eq R F ⊥ q,CompactSequence.restriction_eq R ⊥ F q,
    CategoryTheory.Functor.map_comp,Category.assoc,leg_forget,← Category.assoc,global_out,Category.assoc]

theorem connecting_forget (q : ℕ) :
    (underlying R ⊤).map (connecting R F q) =
      (forget R F q).hom ≫ CompactSequence.δ R F q := by
  let D := underlying R ⊤
  rw [← cancel_epi (preservesColimitIso D (diagram R F q)).inv]
  apply colimit.hom_ext
  intro C
  rw [← Category.assoc,← Category.assoc,ι_preservesColimitIso_inv]
  change D.map (leg R F C q) ≫ D.map _ =
    D.map (leg R F C q) ≫ (forget R F q).hom ≫ _
  rw [← D.map_comp,leg_boundary,D.map_comp,boundary_out,Category.assoc,stage_boundary,
    ← Category.assoc (D.map _),leg_forget,Category.assoc]

end ANNS.ChapterII.SheafModules.Localization
