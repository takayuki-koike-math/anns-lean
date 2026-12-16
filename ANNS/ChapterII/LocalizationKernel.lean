module

public import ANNS.ChapterII.LocalizationSystem

/-! # ANNS II.3.71–72. A compactly supported class dies precisely at a larger compact stage. -/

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

theorem toCompact_zero (C : Compacts X) (q : ℕ) (x : HK R F C q) :
    toCompact R F C q x = 0 ↔ ∃ (L : Compacts X) (i : C ⟶ L), changeK R F i q x = 0 := by
  constructor
  · intro h
    have e : (discardH R (off (outside C)) q).app F x = 0 := by
      rw [← toCompact_discard,ConcreteCategory.comp_apply,h,map_zero]
    cases q with
    | zero =>
      have hz := (ModuleCat.mono_iff_injective _).mp
        (proposition_3_71_modules R (outside C) F).1 (e.trans (map_zero _).symm)
      exact ⟨C,𝟙 C,by rw [hz,map_zero]⟩
    | succ q =>
      obtain ⟨z,rfl⟩ := (exact_iff _ _ (((proposition_3_71_modules R (outside C) F).2 q).2.2) x).mp e
      obtain ⟨L,i,y,hy⟩ := (extend_after_shrinking_iff R F C q z).mp h
      refine ⟨L,i,?_⟩
      rw [changeK,← ConcreteCategory.comp_apply,boundary_shrink R F (reverse i),
        ConcreteCategory.comp_apply,← hy,← ConcreteCategory.comp_apply,
        (((proposition_3_71_modules R (outside L) F).2 q).2.1).1]
      rfl
  · rintro ⟨L,i,h⟩
    rw [← changeK_toCompact R F i q,ConcreteCategory.comp_apply,h,map_zero]

theorem toCompact_eq (C D : Compacts X) (q : ℕ) (x : HK R F C q) (y : HK R F D q) :
    toCompact R F C q x = toCompact R F D q y ↔ ∃ (L : Compacts X) (i : C ⟶ L) (j : D ⟶ L),
      changeK R F i q x = changeK R F j q y := by
  constructor
  · intro h
    let i := homOfLE (le_sup_left : C ≤ C ⊔ D)
    let j := homOfLE (le_sup_right : D ≤ C ⊔ D)
    have he : toCompact R F (C ⊔ D) q (changeK R F i q x - changeK R F j q y) = 0 := by
      rw [map_sub,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
        changeK_toCompact,changeK_toCompact,h,sub_self]
    obtain ⟨L,f,hf⟩ := (toCompact_zero R F _ q _).mp he
    refine ⟨L,i ≫ f,j ≫ f,?_⟩
    rw [map_sub,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
      changeK_comp,changeK_comp,sub_eq_zero] at hf
    exact hf
  · rintro ⟨L,i,j,e⟩
    rw [← changeK_toCompact R F i q,← changeK_toCompact R F j q,
      ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,e]

end ANNS.ChapterII.SheafModules.Localization
