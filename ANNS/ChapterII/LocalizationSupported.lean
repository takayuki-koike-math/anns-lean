module

public import ANNS.ChapterII.LocalizationLift

/-! # ANNS II.3.71–72. Carry a supported differential into any larger, acyclic support family. -/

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
    (W : Opens X) {F : SheafOfModules.{u} R} {U V : Opens X}

open HomologicalComplex ResolutionCycles
open OpenDerived (evaluate intrinsic restrictGlobal asComplex out outGlobal global_out
  localIso coeffResolution)
open MayerVietoris (underlying)
open LocalSequence (off supportGroups)
open DerivedSquare (classIso)
attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69
open ResolutionSign
open OpenDerived (Computes localModel onMap model model_lift)
open CompactMV (lift lift_exists)
open CompactMV.Intrinsic.Elements (classOf)

variable {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (k : CompactMV.FineResolution R a) (hw : Computes R k W)

abbrev supportedComplex (S : Supports X) (K : CochainComplex (SheafOfModules.{u} R) ℕ) :=
  applied (gamma R S) K

abbrev includeMap {S T : Supports X} (i : S.sets ⊆ T.sets)
    (K : CochainComplex (SheafOfModules.{u} R) ℕ) :=
  DerivedChange.cochain (enlargeSupport R i) K

theorem into_injective (q : ℕ) :
    (localModel R k W hw q).inv ≫ boundary R W F q ≫
      (supports_resolution R (off W) (injectiveResolution F) (q+1)).hom =
    homologyMap (onMap R (lift R k) W) q ≫
      (row_exact R W _ (LocalSequence.exact_on_injectives R W F)).δ q (q+1) rfl := by
  simp only [localModel,Iso.trans_inv,Iso.symm_inv,Iso.app_hom,boundary,ambientBoundary,
    Category.assoc,Iso.hom_inv_id_app_assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← model_lift R W k hw,Category.assoc (model R k W hw q).hom,Iso.inv_hom_id_assoc]

theorem at_larger {S T : Supports X} (i : S.sets ⊆ T.sets)
    (h : IsAcyclicResolution (gamma R T) K a) (q : ℕ)
    (x : (cohomologyWithSupports R S q).obj F)
    (z : (supportedComplex R S K).homology q)
    (e : (supports_resolution R S (injectiveResolution F) q).hom x =
      homologyMap (appliedMap (gamma R S) (lift R k)) q z) :
    (canonical (gamma R T) h q).hom ((enlargeH R i q).app F x) =
      homologyMap (includeMap R i K) q z := by
  let I := injectiveResolution F
  let φ := lift R k
  let m := homologyMap (appliedMap (gamma R T) φ) q
  have he : (canonical (gamma R T) h q).hom ≫ m = (supports_resolution R T I q).hom :=
    canonical_lift _ h _ _ (lift_exists R k).choose_spec q
  have hm : IsIso m := by
    have : IsIso ((canonical (gamma R T) h q).hom ≫ m) := by rw [he]; infer_instance
    exact IsIso.of_isIso_comp_left (canonical (gamma R T) h q).hom m
  have hn : (enlargeH R i q).app F ≫ (supports_resolution R T I q).hom =
      (supports_resolution R S I q).hom ≫ homologyMap (includeMap R i I.cocomplex) q :=
    DerivedChange.compare (enlargeSupport R i) I q
  have hc : appliedMap (gamma R S) φ ≫ includeMap R i I.cocomplex =
      includeMap R i K ≫ appliedMap (gamma R T) φ :=
    ((enlargeSupport R i).mapHomologicalComplex _).naturality φ
  apply (ModuleCat.mono_iff_injective m).mp inferInstance
  have hm' : homologyMap (appliedMap (gamma R S) φ) q ≫
      homologyMap (includeMap R i I.cocomplex) q = homologyMap (includeMap R i K) q ≫ m := by
    rw [← homologyMap_comp,hc,homologyMap_comp]
  exact (ConcreteCategory.congr_hom he _).trans ((ConcreteCategory.congr_hom hn x).trans
    ((congrArg (homologyMap (includeMap R i I.cocomplex) q) e).trans (ConcreteCategory.congr_hom hm' z)))

end ANNS.ChapterII.SheafModules.Localization
