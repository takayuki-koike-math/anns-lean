module

public import ANNS.ChapterII.OpenDerivedFine

/-! # ANNS II.3.61, II.3.67. Both restriction maps computed on local sections. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.OpenDerived

universe u

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
    (W : Opens X)

open CompactMV.Intrinsic (onOpen onRing ambient_top ambient onOpen_flabby)
open MayerVietoris (underlying res)
open HomologicalComplex ResolutionCycles ResolutionSign
attribute [local instance] ANNS.ChapterII.sections_additive
variable {F : SheafOfModules.{u} R} {U V T : Opens X}

    {K L : CochainComplex (SheafOfModules.{u} R) ℕ} {a : F ⟶ K.X 0}
    (k : CompactMV.FineResolution R a)
open CompactMV (lift lift_exists)
open MayerVietoris (mv signed signed_map resolution_flabby mv_shortExact fine_shortExact)

theorem map_comm (φ : K ⟶ L) (i : V ≤ U) :
    onMap R φ U ≫ resMap R L i = resMap R K i ≫ onMap R φ V :=
  ((restriction R i).mapHomologicalComplex _).naturality φ

def rowMap (φ : K ⟶ L) (U V : Opens X) : moduleRow R K U V ⟶ moduleRow R L U V where
  τ₁ := onMap R φ ⊤
  τ₂ := biprod.map (onMap R φ U) (onMap R φ V)
  τ₃ := onMap R φ (U ⊓ V)
  comm₁₂ := by
    apply biprod.hom_ext <;> simp only [moduleRow,signed,Category.assoc,
      biprod.lift_fst,biprod.lift_snd,biprod.map_fst,biprod.map_snd,biprod.lift_fst_assoc,
      biprod.lift_snd_assoc,map_comm]
  comm₂₃ := by
    apply biprod.hom_ext' <;> simp only [moduleRow,signed,
      biprod.inl_desc_assoc,biprod.inr_desc_assoc,biprod.inl_map_assoc,biprod.inr_map_assoc,
      biprod.inl_desc,biprod.inr_desc,map_comm,Preadditive.neg_comp,Preadditive.comp_neg]

theorem model_res (i : V ≤ U) (hu : Computes R k U) (hv : Computes R k V) (q : ℕ) :
    (resH R i q).app F ≫ (model R k V hv q).hom =
      (model R k U hu q).hom ≫ homologyMap (resMap R K i) q := by
  let φ := lift R k
  rw [← cancel_mono (homologyMap (onMap R φ V) q),Category.assoc,model_lift,
    Category.assoc,← homologyMap_comp,← map_comm,homologyMap_comp,← Category.assoc,model_lift]
  exact DerivedChange.compare (restriction R i) (injectiveResolution F) q

theorem local_res (i : V ≤ U) (hu : Computes R k U) (hv : Computes R k V) (q : ℕ) :
    (restrict R i q).app F ≫ (localModel R k V hv q).hom =
      (localModel R k U hu q).hom ≫ homologyMap (resMap R K i) q := by
  simp only [restrict,localModel,NatTrans.comp_app,Iso.trans_hom,Iso.symm_hom,
    Iso.app_inv,Category.assoc,Iso.hom_inv_id_app_assoc,model_res]

theorem whole_res (ht : Computes R k ⊤) (hw : Computes R k W) (q : ℕ) :
    (restrictGlobal R W q).app F ≫ (localModel R k W hw q).hom =
      (wholeModel R k ht q).hom ≫ homologyMap (resMap R K le_top) q := by
  simp only [restrictGlobal,localModel,wholeModel,NatTrans.comp_app,Iso.trans_hom,Iso.symm_hom,
    Iso.app_inv,Category.assoc,Iso.hom_inv_id_app_assoc,model_res]

end ANNS.ChapterII.SheafModules.OpenDerived
