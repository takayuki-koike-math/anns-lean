module

public import ANNS.ChapterII.OpenDerivedCohomology
public import ANNS.ChapterII.DerivedSquareAfter

/-! # ANNS II.3.61, II.3.67. Restriction as a natural transformation with global scalars. -/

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

abbrev globalScalars :
    ModuleCat.{u} (R.obj.obj (op W)) ⥤ ModuleCat.{u} (R.obj.obj (op ⊤)) :=
  ModuleCat.restrictScalars.{u} (R.obj.map (homOfLE (le_top : W ≤ ⊤)).op).hom

abbrev evaluate := SheafOfModules.evaluation.{u} R (op W) ⋙ globalScalars R W

abbrev ringOf := R.obj.obj (op ⊤)

theorem res_smul (i : V ≤ U) (r : ringOf R) (s : Sec R F U) :
    res R F i ((R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r) • s) =
      (R.obj.map (homOfLE (le_top : V ≤ ⊤)).op r) • res R F i s := by
  have h := (F.val.map (homOfLE i).op).hom.map_smul (R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r) s
  have e : R.obj.map (homOfLE i).op (R.obj.map (homOfLE (le_top : U ≤ ⊤)).op r) =
      R.obj.map (homOfLE (le_top : V ≤ ⊤)).op r :=
    ConcreteCategory.congr_hom (R.obj.map_comp (homOfLE (le_top : U ≤ ⊤)).op (homOfLE i).op).symm r
  exact h.trans (congrArg (fun y : R.obj.obj (op V) ↦ y • res R F i s) e)

def restriction (i : V ≤ U) : evaluate R U ⟶ evaluate R V where
  app M := ModuleCat.homEquiv.symm {
    toFun := fun s ↦ res R M i s
    map_add' := (M.val.map (homOfLE i).op).hom.map_add
    map_smul' := res_smul R M i }
  naturality := by
    intro A B f
    apply ModuleCat.hom_ext
    ext s
    exact ConcreteCategory.congr_hom ((MayerVietoris.restriction R i).naturality f) s

theorem restriction_comp (i : V ≤ U) (j : T ≤ V) :
    restriction R i ≫ restriction R j = restriction R (j.trans i) := by
  ext M s
  exact ConcreteCategory.congr_hom (MayerVietoris.restriction_comp R M i j) s

theorem restriction_id :
    restriction R (le_refl W) = 𝟙 _ := by
  ext M s
  exact ConcreteCategory.congr_hom (M.val.presheaf.map_id (op W)) s

abbrev H (q : ℕ) := (evaluate R W).rightDerived q

def ambientIso (q : ℕ) :
    H R W q ≅ sheafCohomology X R W q ⋙ globalScalars R W :=
  DerivedSquare.after (SheafOfModules.evaluation R (op W)) (globalScalars R W) q

abbrev intrinsic (q : ℕ) := localModules R W q ⋙ globalScalars R W

def localIso (q : ℕ) : H R W q ≅ intrinsic R W q :=
  ambientIso R W q ≪≫ CategoryTheory.Functor.isoWhiskerRight (modules R W q) (globalScalars R W)

end ANNS.ChapterII.SheafModules.OpenDerived
