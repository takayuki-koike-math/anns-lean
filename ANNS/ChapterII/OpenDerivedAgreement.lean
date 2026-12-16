module

public import ANNS.ChapterII.OpenDerivedBoundary

/-! # ANNS II.3.61, II.3.67. All intrinsic arrows give the previously constructed additive maps. -/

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
variable (F : SheafOfModules.{u} R) {U V T : Opens X}

def out (q : ℕ) :
    intrinsic R W q ⋙ underlying R ⊤ ≅ MayerVietoris.groups R W q :=
  CategoryTheory.Functor.isoWhiskerRight (localIso R W q).symm (underlying R ⊤) ≪≫
    additive R W q

def outGlobal (q : ℕ) :
    sheafCohomology X R ⊤ q ⋙ underlying R ⊤ ≅ MayerVietoris.groups R ⊤ q :=
  CategoryTheory.Functor.isoWhiskerRight (globalIso R q).symm (underlying R ⊤) ≪≫
    additive R ⊤ q

theorem restrict_out (i : V ≤ U) (q : ℕ) :
    (underlying R ⊤).map ((restrict R i q).app F) ≫ (out R V q).hom.app F =
      (out R U q).hom.app F ≫ MayerVietoris.restrictH R F i q := by
  let D := underlying R ⊤
  change D.map ((localIso R U q).inv.app F ≫ _ ≫ (localIso R V q).hom.app F) ≫
    D.map ((localIso R V q).inv.app F) ≫ (additive R V q).hom.app F =
    (D.map ((localIso R U q).inv.app F) ≫ (additive R U q).hom.app F) ≫ _
  rw [← Category.assoc,← D.map_comp,Category.assoc,Category.assoc,Iso.hom_inv_id_app,
    Category.comp_id,D.map_comp,Category.assoc,restrict_compare,Category.assoc]

theorem global_out (q : ℕ) :
    (underlying R ⊤).map ((restrictGlobal R W q).app F) ≫ (out R W q).hom.app F =
      (outGlobal R q).hom.app F ≫ MayerVietoris.restrictH R F le_top q := by
  let D := underlying R ⊤
  change D.map ((globalIso R q).inv.app F ≫ _ ≫ (localIso R W q).hom.app F) ≫
    D.map ((localIso R W q).inv.app F) ≫ (additive R W q).hom.app F =
    (D.map ((globalIso R q).inv.app F) ≫ (additive R ⊤ q).hom.app F) ≫ _
  rw [← Category.assoc,← D.map_comp,Category.assoc,Category.assoc,Iso.hom_inv_id_app,
    Category.comp_id,D.map_comp,Category.assoc,restrict_compare,Category.assoc]

theorem connecting_out (h : U ⊔ V = ⊤) (q : ℕ) :
    (underlying R ⊤).map (connecting R F h q) ≫ (outGlobal R (q+1)).hom.app F =
      (out R (U ⊓ V) q).hom.app F ≫ MayerVietoris.boundary R F h q := by
  let D := underlying R ⊤
  change D.map ((localIso R (U ⊓ V) q).inv.app F ≫ boundary R F h q ≫
      (globalIso R (q+1)).hom.app F) ≫ D.map ((globalIso R (q+1)).inv.app F) ≫
      (additive R ⊤ (q+1)).hom.app F =
    (D.map ((localIso R (U ⊓ V) q).inv.app F) ≫ (additive R (U ⊓ V) q).hom.app F) ≫ _
  rw [← Category.assoc,← D.map_comp,Category.assoc,Category.assoc,Iso.hom_inv_id_app,
    Category.comp_id,D.map_comp,Category.assoc,boundary_compare,Category.assoc]

theorem connecting_natural {F G : SheafOfModules.{u} R} (f : F ⟶ G) (h : U ⊔ V = ⊤) (q : ℕ) :
    connecting R F h q ≫ (sheafCohomology X R ⊤ (q+1)).map f =
      (intrinsic R (U ⊓ V) q).map f ≫ connecting R G h q := by
  let D := underlying R ⊤
  apply D.map_injective
  rw [D.map_comp,D.map_comp,← cancel_mono ((outGlobal R (q+1)).hom.app G),Category.assoc,
    Category.assoc (D.map ((intrinsic R _ _).map f)),connecting_out]
  have he := (outGlobal R (q+1)).hom.naturality f
  have ht := (out R (U ⊓ V) q).hom.naturality f
  change D.map ((sheafCohomology X R ⊤ (q+1)).map f) ≫ _ =
    _ ≫ (MayerVietoris.groups R ⊤ (q+1)).map f at he
  change D.map ((intrinsic R (U ⊓ V) q).map f) ≫ _ =
    _ ≫ (MayerVietoris.groups R (U ⊓ V) q).map f at ht
  rw [he,← Category.assoc,connecting_out,Category.assoc,MayerVietoris.proposition_3_67_natural,
    ← Category.assoc,← ht,Category.assoc]

theorem outGlobal_id (q : ℕ) : (outGlobal R q).hom.app F = 𝟙 _ := by
  let D := underlying R ⊤
  let a := (ambientIso R ⊤ q).app F
  have e : (outGlobal R q).hom.app F = D.map a.inv ≫ D.map a.hom := by
    ext x
    rfl
  rw [e,← D.map_comp,Iso.inv_hom_id,D.map_id]
  rfl

theorem out_eq (q : ℕ) : (out R W q).hom.app F = (comparison R W q).inv.app F := by
  let D := underlying R ⊤
  let a := (ambientIso R W q).app F
  let b := (globalScalars R W).map ((modules R W q).inv.app F)
  have e : (out R W q).hom.app F = (D.map b ≫ D.map a.inv) ≫ D.map a.hom := by
    rw [← D.map_comp]
    rfl
  rw [e,Category.assoc,← D.map_comp,Iso.inv_hom_id,D.map_id,Category.comp_id]
  rfl

end ANNS.ChapterII.SheafModules.OpenDerived
