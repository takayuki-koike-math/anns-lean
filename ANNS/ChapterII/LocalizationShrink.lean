module

public import ANNS.ChapterII.LocalizationChange

/-! # ANNS II.3.71–72. Naturality of the boundary for inclusions of closed supports. -/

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

theorem shrink_additive (i : V ≤ U) (q : ℕ) :
    LocalSequence.δ R U F q ≫ (underlying R ⊤).map ((enlargeH R (off_subset i) (q+1)).app F) =
      MayerVietoris.restrictH R F i q ≫ LocalSequence.δ R V F q := by
  let I := injectiveResolution F
  have he := HomologySequence.δ_naturality (shrink R I.cocomplex i)
    (LocalSequence.exact_on_injectives R U F) (LocalSequence.exact_on_injectives R V F)
    q (q+1) rfl
  rw [← cancel_mono (LocalSequence.compare R (off V) (injectiveResolution F) (q+1)).hom,
    Category.assoc,change_compare,← Category.assoc,LocalSequence.cmp₃,
    Category.assoc,Category.assoc,LocalSequence.cmp₃]
  simp only [MayerVietoris.restrictH,Category.assoc,Iso.inv_hom_id_assoc]
  exact congrArg (fun f ↦ (MayerVietoris.comparison R I U q).hom ≫ f) he

theorem boundary_shrink (i : V ≤ U) (q : ℕ) :
    boundary R U F q ≫ (enlargeH R (off_subset i) (q+1)).app F =
      (OpenDerived.restrict R i q).app F ≫ boundary R V F q := by
  let D := underlying R ⊤
  apply D.map_injective
  rw [D.map_comp,D.map_comp,boundary_out,boundary_out,Category.assoc,shrink_additive,
    ← Category.assoc (D.map _),OpenDerived.restrict_out,Category.assoc]

variable [T2Space X]
open CompactSequence (outside)

theorem compact_supports (C : Compacts X) : (off (outside C)).sets ⊆ (Supports.compact X).sets := by
  intro S hs
  exact C.isCompact.of_isClosed_subset hs.1 (fun _ hx ↦ not_not.mp (hs.2 hx))

def stageMap (K : CochainComplex (SheafOfModules.{u} R) ℕ) (C : Compacts X) :
    LocalSequence.seq R (outside C) K ⟶ CompactSequence.seq R K where
  τ₁ := change R K (compact_supports C)
  τ₂ := 𝟙 _
  τ₃ := CompactSequence.fromStage R K C
  comm₁₂ := by rw [Category.comp_id]; rfl
  comm₂₃ := by rw [Category.id_comp]; exact CompactSequence.toEnd_eq R K C

theorem stage_boundary (C : Compacts X) (q : ℕ) :
    LocalSequence.δ R (outside C) F q ≫
        (underlying R ⊤).map ((enlargeH R (compact_supports C) (q+1)).app F) =
      colimit.ι (CompactSequence.cohomologyDiagram R F q) C ≫ CompactSequence.δ R F q := by
  let I := injectiveResolution F
  have he := HomologySequence.δ_naturality (stageMap R I.cocomplex C)
    (LocalSequence.exact_on_injectives R (outside C) F) (CompactSequence.exact_on_injectives R F)
    q (q+1) rfl
  rw [← cancel_mono (LocalSequence.compare R (Supports.compact X) (injectiveResolution F) (q+1)).hom,
    Category.assoc,change_compare,← Category.assoc,LocalSequence.cmp₃,Category.assoc,
    Category.assoc,CompactSequence.cmp₃,← Category.assoc (colimit.ι _ _),
    CompactSequence.leg_comparison,Category.assoc]
  exact congrArg (fun f ↦ (MayerVietoris.comparison R I (outside C) q).hom ≫ f) he

end ANNS.ChapterII.SheafModules.Localization
