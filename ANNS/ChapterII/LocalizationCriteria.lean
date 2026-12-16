module

public import ANNS.ChapterII.LocalizationElements

/-! # ANNS II.3.71–72. Three exactness tests using classes on particular complements. -/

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

theorem exact_iff {Λ : Type u} [Ring Λ] {A B C : ModuleCat.{u} Λ}
    (f : A ⟶ B) (g : B ⟶ C) (e : ExactPair f g) (z : B) :
    g z = 0 ↔ ∃ x : A, f x = z := by
  obtain ⟨w,h⟩ := e
  constructor
  · exact (ShortComplex.moduleCat_exact_iff _).mp h z
  · rintro ⟨x,rfl⟩
    rw [← ConcreteCategory.comp_apply,w]
    rfl

theorem compact_lift_iff (q : ℕ) (x : (sheafCohomology X R ⊤ q).obj F) :
    (∃ z, (discardH R (Supports.compact X) q).app F z = x) ↔
    ∃ C : Compacts X, (restrictGlobal R (outside C) q).app F x = 0 := by
  rw [← restriction_zero,exact_iff _ _ (((proposition_3_72_modules R F).2 q).1)]

theorem boundary_iff (q : ℕ) (z : (compactCohomology R (q+1)).obj F) :
    (discardH R (Supports.compact X) (q+1)).app F z = 0 ↔
      ∃ (C : Compacts X) (x : (intrinsic R (outside C) q).obj F),
        (enlargeH R (compact_supports C) (q+1)).app F (boundary R (outside C) F q x) = z := by
  rw [exact_iff _ _ (((proposition_3_72_modules R F).2 q).2.2)]
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨C,x,rfl⟩ := representative R F q y
    exact ⟨C,x,ConcreteCategory.congr_hom (leg_boundary R F C q).symm x⟩
  · rintro ⟨C,x,rfl⟩
    exact ⟨leg R F C q x,ConcreteCategory.congr_hom (leg_boundary R F C q) x⟩

theorem extend_after_shrinking_iff (C : Compacts X) (q : ℕ)
    (x : (intrinsic R (outside C) q).obj F) :
    (enlargeH R (compact_supports C) (q+1)).app F (boundary R (outside C) F q x) = 0 ↔
      ∃ (K : Compacts X) (i : C ⟶ K) (z : (sheafCohomology X R ⊤ q).obj F),
        (restrictGlobal R (outside K) q).app F z = (restrict R (reverse i) q).app F x := by
  rw [← ConcreteCategory.comp_apply,← leg_boundary,
    ConcreteCategory.comp_apply,exact_iff _ _ (((proposition_3_72_modules R F).2 q).2.1)]
  constructor
  · rintro ⟨y,he⟩
    rw [restriction_eq R F C,ConcreteCategory.comp_apply,leg_eq] at he
    obtain ⟨K,i,j,h⟩ := he
    rw [← ConcreteCategory.comp_apply,← NatTrans.comp_app,restrictGlobal_comp] at h
    exact ⟨K,j,y,h⟩
  · rintro ⟨K,i,z,h⟩
    refine ⟨z,?_⟩
    rw [restriction_eq R F K,ConcreteCategory.comp_apply,h,← leg_comp R F i,ConcreteCategory.comp_apply]

end ANNS.ChapterII.SheafModules.Localization
