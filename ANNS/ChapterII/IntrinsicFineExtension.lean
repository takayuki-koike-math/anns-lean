module

public import ANNS.ChapterII.IntrinsicFine

/-! # ANNS II.3.74. Compute both extensions on intrinsic compactly supported cochains. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.CompactMV.Intrinsic

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open MayerVietoris (res underlying)
open HomologicalComplex
variable [T2Space X]

open MayerVietoris (signed signed_map resolution_flabby)
open ResolutionCycles ResolutionSign
attribute [local instance] lemma_3_69
variable {F : SheafOfModules.{u} R} {U V T : Opens X}
    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    [LocallyCompactSpace X] [ParacompactSpace X]
    (k : FineResolution R a)

abbrev localExtension (K : CochainComplex (SheafOfModules.{u} R) ℕ) (i : U ≤ V) :
    localComplex R U K ⟶ localComplex R V K :=
  DerivedChange.cochain (extendSections R i) K

abbrev wholeExtension (K : CochainComplex (SheafOfModules.{u} R) ℕ) (U : Opens X) :
    localComplex R U K ⟶ applied (gamma R (Supports.compact X)) K :=
  DerivedChange.cochain (extendSectionsTop R U) K

omit [LocallyCompactSpace X] [ParacompactSpace X] in
theorem complexes_extend (K : CochainComplex (SheafOfModules.{u} R) ℕ) (i : U ≤ V) :
    (complexes R U K).hom ≫ localExtension R K i = moduleMap R K i ≫ (complexes R V K).hom := by
  apply HomologicalComplex.hom_ext
  intro q
  exact (restrictIso R U).hom_inv_id_app_assoc _ _

omit [LocallyCompactSpace X] [ParacompactSpace X] in
theorem complexes_whole (K : CochainComplex (SheafOfModules.{u} R) ℕ) :
    (complexes R W K).hom ≫ wholeExtension R K W =
      DerivedChange.cochain (enlargeSupport R (toCompact W)) K := by
  apply HomologicalComplex.hom_ext
  intro q
  exact (restrictIso R W).hom_inv_id_app_assoc _ _

theorem fine_extend (i : U ≤ V) (q : ℕ) :
    (extension R i q).app F ≫ (localFine R k V q).hom =
      (localFine R k U q).hom ≫ homologyMap (localExtension R K i) q := by
  simp only [extension,NatTrans.comp_app,localFine,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    homologyMapIso_hom,Category.assoc,Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc ((enlargeH R _ _).app F),ambient_extend,Category.assoc,
      ← homologyMap_comp,← complexes_extend,homologyMap_comp]

theorem fine_whole (q : ℕ) :
    (extensionTop R W q).app F ≫ (wholeFine R k q).hom =
      (localFine R k W q).hom ≫ homologyMap (wholeExtension R K W) q := by
  simp only [extensionTop,NatTrans.comp_app,localFine,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    homologyMapIso_hom,Category.assoc]
  rw [ambient_whole,← homologyMap_comp,complexes_whole]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
