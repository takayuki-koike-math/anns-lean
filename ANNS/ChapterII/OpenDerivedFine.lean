module

public import ANNS.ChapterII.OpenDerivedSequence
public import ANNS.ChapterII.FineConnectingFormula
public import ANNS.ChapterII.CompactMVFineComparison

/-! # ANNS II.3.61, II.3.67. Fine resolutions which compute on a prescribed open. -/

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

abbrev onMap (φ : K ⟶ L) (W : Opens X) := appliedMap (evaluate R W) φ

/-- This is imposed only on opens where the resolution is used.
It does not require the open to be paracompact. -/
abbrev Computes (k : CompactMV.FineResolution R a) (W : Opens X) : Prop :=
  QuasiIso (onMap R (lift R k) W)

theorem computes_of_acyclic (k : CompactMV.FineResolution R a) (W : Opens X)
    (h : ∀ i, definition_3_48 (SheafOfModules.evaluation R (op W)) (K.X i)) :
    Computes R k W :=
  resolution_isQuasiIso (evaluate R W)
    (DerivedSquare.after_resolution _ (globalScalars R W) (a := a)
      ⟨k.mono,k.first,k.exact,h⟩)
    (injectiveResolution F) (lift R k) (lift_exists R k).choose_spec

def model (k : CompactMV.FineResolution R a) (W : Opens X) (hw : Computes R k W) (q : ℕ) :
    (H R W q).obj F ≅ (asComplex R W K).homology q :=
  coeffResolution R F (injectiveResolution F) W q ≪≫
    (asIso (homologyMap (onMap R (lift R k) W) q)).symm

theorem model_lift (hw : Computes R k W) (q : ℕ) :
    (model R k W hw q).hom ≫ homologyMap (onMap R (lift R k) W) q =
      (coeffResolution R F (injectiveResolution F) W q).hom := by
  rw [model,Iso.trans_hom,Iso.symm_hom,Category.assoc,asIso_inv,IsIso.inv_hom_id,Category.comp_id]

theorem model_canonical (hw : Computes R k W) (h : IsAcyclicResolution (evaluate R W) K a)
    (q : ℕ) : model R k W hw q = canonical (evaluate R W) h q := by
  apply Iso.ext
  rw [← cancel_mono (homologyMap (onMap R (lift R k) W) q),model_lift]
  exact (canonical_lift _ h _ _ (lift_exists R k).choose_spec q).symm

def localModel (k : CompactMV.FineResolution R a) (W : Opens X) (hw : Computes R k W) (q : ℕ) :
    (intrinsic R W q).obj F ≅ (asComplex R W K).homology q :=
  ((localIso R W q).app F).symm ≪≫ model R k W hw q

def wholeModel (k : CompactMV.FineResolution R a) (ht : Computes R k ⊤) (q : ℕ) :
    (sheafCohomology X R ⊤ q).obj F ≅ (asComplex R ⊤ K).homology q :=
  ((globalIso R q).app F).symm ≪≫ model R k ⊤ ht q

end ANNS.ChapterII.SheafModules.OpenDerived
