module

public import ANNS.ChapterII.LocalizationCompact
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits

/-! # ANNS II.3.71–72. Vanishing and equality in the germ at infinity. Tests on actual complements. -/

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

theorem representative (q : ℕ) (x : atInfinity R F q) :
    ∃ (C : Compacts X) (s : (intrinsic R (outside C) q).obj F), leg R F C q s = x :=
  Concrete.colimit_exists_rep (diagram R F q) x

theorem leg_eq (q : ℕ) (C D : Compacts X)
    (s : (intrinsic R (outside C) q).obj F) (t : (intrinsic R (outside D) q).obj F) :
    leg R F C q s = leg R F D q t ↔
      ∃ (K : Compacts X) (i : C ⟶ K) (j : D ⟶ K),
        (restrict R (reverse i) q).app F s = (restrict R (reverse j) q).app F t := by
  constructor
  · intro h
    exact Concrete.colimit_exists_of_rep_eq.{u,u,u} (diagram R F q) _ _ h
  · rintro ⟨K,i,j,h⟩
    rw [← leg_comp R F i q,← leg_comp R F j q,ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply,h]

theorem leg_zero (q : ℕ) (C : Compacts X) (s : (intrinsic R (outside C) q).obj F) :
    leg R F C q s = 0 ↔
      ∃ (K : Compacts X) (i : C ⟶ K), (restrict R (reverse i) q).app F s = 0 := by
  have hv : leg R F C q 0 = 0 := map_zero _
  rw [← hv,leg_eq]
  constructor
  · rintro ⟨K,i,j,h⟩
    exact ⟨K,i,h.trans (map_zero _)⟩
  · rintro ⟨K,i,h⟩
    exact ⟨K,i,i,h.trans (map_zero _).symm⟩

theorem restriction_zero (q : ℕ) (x : (sheafCohomology X R ⊤ q).obj F) :
    restrictionAtInfinity R F q x = 0 ↔
      ∃ C : Compacts X, (restrictGlobal R (outside C) q).app F x = 0 := by
  constructor
  · intro h
    rw [restriction_eq R F ⊥,ConcreteCategory.comp_apply,leg_zero] at h
    obtain ⟨C,i,h⟩ := h
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,restrictGlobal_comp] at h
    exact ⟨C,h⟩
  · rintro ⟨C,h⟩
    rw [restriction_eq R F C,ConcreteCategory.comp_apply,h,map_zero]

end ANNS.ChapterII.SheafModules.Localization
