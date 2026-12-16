module

public import ANNS.ChapterII.OpenDerivedFineMaps

/-! # ANNS II.3.61, II.3.67. Computing the connecting arrow. Only X and U ∩ V must compute cohomology. -/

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

variable (ht : Computes R k ⊤) (hi : Computes R k (U ⊓ V))

theorem model_boundary (h : U ⊔ V = ⊤) (q : ℕ) :
    boundary R F h q ≫ (model R k ⊤ ht (q+1)).hom =
      (model R k (U ⊓ V) hi q).hom ≫ (module_short R K (fine_shortExact R K h k.fine)).δ
        q (q+1) rfl := by
  let I := injectiveResolution F
  let s := module_short R I.cocomplex (mv_shortExact R I.cocomplex h (resolution_flabby R I))
  let t := module_short R K (fine_shortExact R K h k.fine)
  have e : t.δ q (q+1) rfl ≫ homologyMap (onMap R (lift R k) ⊤) (q+1) =
      homologyMap (onMap R (lift R k) (U ⊓ V)) q ≫ s.δ q (q+1) rfl :=
    HomologySequence.δ_naturality (rowMap R (lift R k) U V) t s q (q+1) rfl
  rw [← cancel_mono (homologyMap (onMap R (lift R k) ⊤) (q+1)),Category.assoc,model_lift,
    Category.assoc (model R k (U ⊓ V) hi q).hom,e,← Category.assoc (model R k (U ⊓ V) hi q).hom,
    model_lift]
  simp only [boundary,Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem fine_connecting (h : U ⊔ V = ⊤) (q : ℕ) :
    connecting R F h q ≫ (wholeModel R k ht (q+1)).hom =
      (localModel R k (U ⊓ V) hi q).hom ≫
        (module_short R K (fine_shortExact R K h k.fine)).δ q (q+1) rfl := by
  simp only [connecting,localModel,wholeModel,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    Category.assoc,Iso.hom_inv_id_app_assoc,model_boundary R k ht hi]

theorem fine_boundary (h : U ⊔ V = ⊤) (q : ℕ) :
    (localModel R k (U ⊓ V) hi q).inv ≫ connecting R F h q =
      (module_short R K (fine_shortExact R K h k.fine)).δ q (q+1) rfl ≫
        (wholeModel R k ht (q+1)).inv := by
  rw [← cancel_mono (wholeModel R k ht (q+1)).hom,Category.assoc,fine_connecting R k ht hi,
    Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end ANNS.ChapterII.SheafModules.OpenDerived
