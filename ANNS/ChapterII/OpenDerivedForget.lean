module

public import ANNS.ChapterII.OpenDerivedRestrictions
public import ANNS.ChapterII.DerivedSquareCompose

/-! # ANNS II.3.61, II.3.67. Agreement with the additive restriction maps of II.3.67. -/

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

open DerivedSquare (classIso)
variable {K L : CochainComplex (SheafOfModules.{u} R) ℕ}
    (I : InjectiveResolution F)

abbrev asComplex (K : CochainComplex (SheafOfModules.{u} R) ℕ) := applied (evaluate R W) K

abbrev resMap (K : CochainComplex (SheafOfModules.{u} R) ℕ) (i : V ≤ U) :=
  DerivedChange.cochain (restriction R i) K

def additive (q : ℕ) : H R W q ⋙ underlying R ⊤ ≅ MayerVietoris.groups R W q :=
  CategoryTheory.Functor.isoWhiskerRight (ambientIso R W q) (underlying R ⊤)

theorem forget_compare (q : ℕ) :
    (additive R W q).hom.app F ≫ (MayerVietoris.comparison R I W q).hom =
    (underlying R ⊤).map (I.isoRightDerivedObj (evaluate R W) q).hom ≫
      (classIso (underlying R ⊤) (asComplex R W I.cocomplex) q).inv := by
  let P := globalScalars R W
  let D := underlying R ⊤
  let B := SheafOfModules.evaluation R (op W)
  let T := applied B I.cocomplex
  have e : (ambientIso R W q).hom.app F ≫ P.map (I.isoRightDerivedObj B q).hom =
      (I.isoRightDerivedObj (evaluate R W) q).hom ≫ (classIso P T q).hom :=
    DerivedSquare.after_injective B P I q
  change D.map ((ambientIso R W q).hom.app F) ≫
      D.map (P.map (I.isoRightDerivedObj B q).hom) ≫ (classIso (P ⋙ D) T q).inv = _
  rw [← Category.assoc,← D.map_comp,e,D.map_comp,DerivedSquare.class_comp_inv,
    Category.assoc,← Category.assoc (D.map (classIso P T q).hom),← D.map_comp,
    Iso.hom_inv_id,D.map_id,Category.id_comp]
  rfl

theorem restrict_compare (i : V ≤ U) (q : ℕ) :
    (underlying R ⊤).map ((resH R i q).app F) ≫ (additive R V q).hom.app F =
      (additive R U q).hom.app F ≫ MayerVietoris.restrictH R F i q := by
  let J := injectiveResolution F
  let D := underlying R ⊤
  let φ := resMap R J.cocomplex i
  have hn := congrArg D.map (DerivedChange.compare (restriction R i) J q)
  rw [D.map_comp,D.map_comp] at hn
  have he : D.map (homologyMap φ q) ≫ (classIso D (asComplex R V J.cocomplex) q).inv =
      (classIso D (asComplex R U J.cocomplex) q).inv ≫
        homologyMap (MayerVietoris.restrictComplex R J.cocomplex i) q :=
    ShortComplex.mapHomologyIso_inv_naturality ((shortComplexFunctor _ _ q).map φ) D
  rw [← cancel_mono (MayerVietoris.comparison R (injectiveResolution F) V q).hom,Category.assoc,
    forget_compare R V F J,← Category.assoc]
  rw [MayerVietoris.restrictH]
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rw [← Category.assoc ((additive R U q).hom.app F),forget_compare,Category.assoc,
    ← he,← Category.assoc,← Category.assoc]
  exact congrArg (· ≫ (classIso D (asComplex R V J.cocomplex) q).inv) hn

end ANNS.ChapterII.SheafModules.OpenDerived
