module

public import ANNS.ChapterII.LocalizationKernel

/-! # ANNS II.3.71–72. Every compactly supported class comes from the cohomology supported on a compact set. -/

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

theorem compact_kernel_rep (q : ℕ) (y : (compactCohomology R q).obj F)
    (e : (discardH R (Supports.compact X) q).app F y = 0) :
    ∃ (C : Compacts X) (x : HK R F C q), toCompact R F C q x = y := by
  cases q with
  | zero =>
    have h := (ModuleCat.mono_iff_injective _).mp
      (proposition_3_72_modules R F).1 (e.trans (map_zero _).symm)
    exact ⟨⊥,0,(map_zero _).trans h.symm⟩
  | succ q =>
    obtain ⟨C,x,h⟩ := (boundary_iff R F q y).mp e
    exact ⟨C,_,h⟩

theorem compact_rep (q : ℕ) (y : (compactCohomology R q).obj F) :
    ∃ (C : Compacts X) (x : HK R F C q), toCompact R F C q x = y := by
  obtain ⟨C,hC⟩ := (compact_lift_iff R F q ((discardH R (Supports.compact X) q).app F y)).mp
    ⟨y,rfl⟩
  obtain ⟨x,hx⟩ := (exact_iff _ _ (((proposition_3_71_modules R (outside C) F).2 q).1) _).mp hC
  have he : (discardH R (Supports.compact X) q).app F (y - toCompact R F C q x) = 0 := by
    rw [map_sub,← ConcreteCategory.comp_apply,toCompact_discard,hx,sub_self]
  obtain ⟨D,z,hz⟩ := compact_kernel_rep R F q _ he
  let i := homOfLE (le_sup_left : C ≤ C ⊔ D)
  let j := homOfLE (le_sup_right : D ≤ C ⊔ D)
  refine ⟨C ⊔ D,changeK R F j q z + changeK R F i q x,?_⟩
  rw [map_add,← ConcreteCategory.comp_apply,← ConcreteCategory.comp_apply,
    changeK_toCompact,changeK_toCompact,hz,sub_add_cancel]

end ANNS.ChapterII.SheafModules.Localization
