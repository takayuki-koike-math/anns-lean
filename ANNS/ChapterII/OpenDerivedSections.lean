module

public import ANNS.ChapterII.IntrinsicSupport
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact

/-! # ANNS II.3.61, II.3.67. Sections over an open and global sections of its restriction. -/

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
open HomologicalComplex ResolutionCycles
attribute [local instance] ANNS.ChapterII.sections_additive
variable (F : SheafOfModules.{u} R) {U V T : Opens X}

abbrev scalars :
    ModuleCat.{u} ((onRing R W).obj.obj (op ⊤)) ⥤ ModuleCat.{u} (R.obj.obj (op W)) :=
  ModuleCat.restrictScalars.{u} (R.obj.map (homOfLE (ambient_top W).le).op).hom

abbrev localEval := SheafOfModules.evaluation.{u} (onRing R W) (op ⊤)

abbrev localSections := onOpen R W ⋙ localEval R W ⋙ scalars R W

def toLocal :
    SheafOfModules.evaluation.{u} R (op W) ⟶ localSections R W where
  app M := M.val.map (homOfLE (ambient_top W).le).op
  naturality := by
    intro A B f
    apply ModuleCat.hom_ext
    ext s
    exact ConcreteCategory.congr_hom ((MayerVietoris.restriction R (ambient_top W).le).naturality f) s

theorem restriction_inverse {W D : Opens X} (h : W = D) (s : Sec R F W) :
    res R F h.le (res R F h.ge s) = s := by
  apply sec_ext R F
  intro x hx
  rw [MayerVietoris.res_germ R F _ _ hx,MayerVietoris.res_germ R F _ _ (h.le hx)]

instance toLocal_iso : IsIso (toLocal R W) := by
  apply +allowSynthFailures NatIso.isIso_of_isIso_app
  intro M
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hi : Function.LeftInverse (res R M (ambient_top W).ge)
      (res R M (ambient_top W).le) := restriction_inverse R M (ambient_top W).symm
  have hs : Function.RightInverse (res R M (ambient_top W).ge)
      (res R M (ambient_top W).le) := restriction_inverse R M (ambient_top W)
  exact ⟨hi.injective,hs.surjective⟩

def sectionsIso : SheafOfModules.evaluation.{u} R (op W) ≅ localSections R W :=
  asIso (toLocal R W)

end ANNS.ChapterII.SheafModules.OpenDerived
