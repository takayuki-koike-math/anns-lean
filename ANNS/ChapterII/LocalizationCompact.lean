module

public import ANNS.ChapterII.LocalizationComparison

/-! # ANNS II.3.71–72. The long exact sequence of cohomology at infinity in modules. -/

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

open CompactMV.Intrinsic (reflect_exact)

theorem proposition_3_72_modules :
    Mono ((discardH R (Supports.compact X) 0).app F) ∧ ∀ q : ℕ,
    ExactPair ((discardH R (Supports.compact X) q).app F) (restrictionAtInfinity R F q) ∧
    ExactPair (restrictionAtInfinity R F q) (connecting R F q) ∧
    ExactPair (connecting R F q) ((discardH R (Supports.compact X) (q+1)).app F) := by
  refine ⟨discard_mono R F _,fun q ↦ ?_⟩
  obtain ⟨ha,hb,hc⟩ := (CompactSequence.proposition_3_72 R F).2 q
  have he : (underlying R ⊤).map (connecting R F q) ≫ (Iso.refl _).hom =
      (forget R F q).hom ≫ CompactSequence.δ R F q :=
    (Category.comp_id _).trans (connecting_forget R F q)
  exact ⟨reflect_exact R (ha.transport (Iso.refl _) ((outGlobal R q).app F)
      (forget R F q) (discard_out R F _ q) (restriction_forget R F q)),
    reflect_exact R (hb.transport ((outGlobal R q).app F) (forget R F q)
      (Iso.refl _) (restriction_forget R F q) he),
    reflect_exact R (hc.transport (forget R F q) (Iso.refl _)
      ((outGlobal R (q+1)).app F) he (discard_out R F _ (q+1)))⟩

variable {F G : SheafOfModules.{u} R} (f : F ⟶ G)

def diagramMap (q : ℕ) : diagram R F q ⟶ diagram R G q where
  app C := (intrinsic R (outside C) q).map f
  naturality := fun _ _ i ↦ ((restrict R (reverse i) q).naturality f).symm

def limitMap (q : ℕ) : atInfinity R F q ⟶ atInfinity R G q :=
  colim.map (diagramMap R f q)

theorem leg_map (C : Compacts X) (q : ℕ) :
    leg R F C q ≫ limitMap R f q =
      (intrinsic R (outside C) q).map f ≫ leg R G C q :=
  colimit.ι_map (diagramMap R f q) C

theorem restriction_natural (q : ℕ) :
    (sheafCohomology X R ⊤ q).map f ≫ restrictionAtInfinity R G q =
      restrictionAtInfinity R F q ≫ limitMap R f q := by
  rw [restrictionAtInfinity,restrictionAtInfinity,Category.assoc,leg_map,
    ← Category.assoc,(restrictGlobal R (outside ⊥) q).naturality f,Category.assoc]

theorem connecting_natural (q : ℕ) :
    connecting R F q ≫ (compactCohomology R (q+1)).map f =
      limitMap R f q ≫ connecting R G q := by
  apply colimit.hom_ext
  intro C
  change leg R F C q ≫ _ = leg R F C q ≫ _
  rw [← Category.assoc,← Category.assoc (leg R F C q),leg_map,leg_boundary,Category.assoc,
    Category.assoc,leg_boundary]
  have he := (enlargeH R (compact_supports C) (q+1)).naturality f
  rw [← he,← Category.assoc,boundary_natural,Category.assoc]

end ANNS.ChapterII.SheafModules.Localization
