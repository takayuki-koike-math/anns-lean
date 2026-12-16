module

public import ANNS.ChapterII.IntrinsicLocalRow

/-! # ANNS II.3.74. Agreement of intrinsic connecting maps on arbitrary ambient fine resolutions. -/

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

theorem whole_compat (q : ℕ) :
    (wholeModules R q).inv.app F ≫ (ambientFine R k ⊤ q).hom ≫
        homologyMap (wholeComplexIso R K).hom q = (wholeFine R k q).hom := by
  have e : (wholeModules R q).hom.app F ≫ (wholeFine R k q).hom =
      (ambientFine R k ⊤ q).hom ≫ homologyMap (wholeComplexIso R K).hom q :=
    ambient_whole R ⊤ k q
  rw [← e,Iso.inv_hom_id_app_assoc]

theorem fine_connecting (h : U ⊔ V = ⊤) (q : ℕ) :
    moduleConnecting R F h q ≫ (localFine R k (U ⊓ V) (q+1)).hom =
      (wholeFine R k q).hom ≫ (local_short R h k.fine).δ q (q+1) rfl := by
  let t := module_short R K (fine_shortExact R K h k.fine)
  let s := local_short R h k.fine
  have he : t.δ q (q+1) rfl ≫ homologyMap (complexes R (U ⊓ V) K).hom (q+1) =
      homologyMap (wholeComplexIso R K).hom q ≫ s.δ q (q+1) rfl :=
    HomologySequence.δ_naturality (localRowIso R K U V).hom t s q (q+1) rfl
  simp only [moduleConnecting,localFine,Iso.trans_hom,Iso.symm_hom,Iso.app_inv,
    homologyMapIso_hom,Category.assoc,Iso.hom_inv_id_app_assoc]
  rw [← Category.assoc (ambientBoundary R F h q),fine_ambient_boundary,Category.assoc
    (ambientFine R k ⊤ q).hom,he,← Category.assoc _ (homologyMap (wholeComplexIso R K).hom q),
    ← Category.assoc,← Category.assoc,Category.assoc ((wholeModules R q).inv.app F)
      (ambientFine R k ⊤ q).hom,whole_compat]

theorem local_boundary_fine (h : U ⊔ V = ⊤) (q : ℕ) :
    (wholeFine R k q).inv ≫ moduleConnecting R F h q =
      (local_short R h k.fine).δ q (q+1) rfl ≫ (localFine R k (U ⊓ V) (q+1)).inv := by
  rw [← cancel_mono (localFine R k (U ⊓ V) (q+1)).hom,Category.assoc,fine_connecting,
    Iso.inv_hom_id_assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]

end ANNS.ChapterII.SheafModules.CompactMV.Intrinsic
