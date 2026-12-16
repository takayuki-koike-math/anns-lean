module

public import ANNS.ChapterII.OpenDerivedAgreement
public import ANNS.ChapterII.IntrinsicModuleSequence

/-! # ANNS II.3.61, II.3.67. Comparison on the direct sum over the two opens. -/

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

variable (F : SheafOfModules.{u} R) {U V T : Opens X}

open MayerVietoris (left right)
open CompactMV.Intrinsic (reflect_exact)
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

def moduleDiagonal (U V : Opens X) (q : ℕ) :
    (sheafCohomology X R ⊤ q).obj F ⟶ (intrinsic R U q).obj F ⊞ (intrinsic R V q).obj F :=
  biprod.lift ((restrictGlobal R U q).app F) ((restrictGlobal R V q).app F)

def moduleSubtract (U V : Opens X) (q : ℕ) :
    (intrinsic R U q).obj F ⊞ (intrinsic R V q).obj F ⟶ (intrinsic R (U ⊓ V) q).obj F :=
  biprod.desc ((restrict R inf_le_left q).app F) (-((restrict R inf_le_right q).app F))

def modulePair (U V : Opens X) (q : ℕ) :=
  (underlying R ⊤).mapBiprod ((intrinsic R U q).obj F) ((intrinsic R V q).obj F) ≪≫
    biprod.mapIso ((out R U q).app F) ((out R V q).app F)

theorem diagonal_out (U V : Opens X) (q : ℕ) :
    (underlying R ⊤).map (moduleDiagonal R F U V q) ≫ (modulePair R F U V q).hom =
      (outGlobal R q).hom.app F ≫ left R F U V q := by
  rw [moduleDiagonal,modulePair,Iso.trans_hom,← Category.assoc,biprod.map_lift_mapBiprod]
  apply biprod.hom_ext <;> simp only [left,biprod.mapIso_hom,Category.assoc,biprod.lift_fst,
    biprod.lift_snd,biprod.map_fst,biprod.map_snd,biprod.lift_fst_assoc,biprod.lift_snd_assoc,
    Iso.app_hom,global_out]

theorem subtract_out (U V : Opens X) (q : ℕ) :
    (underlying R ⊤).map (moduleSubtract R F U V q) ≫ (out R (U ⊓ V) q).hom.app F =
      (modulePair R F U V q).hom ≫ right R F U V q := by
  rw [moduleSubtract,← biprod.mapBiprod_hom_desc,modulePair,Iso.trans_hom,
    Category.assoc,Category.assoc,CategoryTheory.Functor.map_neg]
  congr 1
  apply biprod.hom_ext' <;> simp [right] <;> exact restrict_out R F _ q

end ANNS.ChapterII.SheafModules.OpenDerived
