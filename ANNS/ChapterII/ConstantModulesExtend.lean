module

public import ANNS.ChapterII.ConstantModulesPresheaf

/-! # ANNS II.3.58, II.3.66. Recover the action of locally constant sections by module sheafification. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

universe u
variable {X : TopCat.{u}} {A : Type u} [Ring A]
    {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    (α : constRing X A ⟶ R.obj)
    [Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) α]
    [Presheaf.IsLocallySurjective (Opens.grothendieckTopology X) α]

def assemble (F : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} A) :
    PresheafOfModules.{u} (constRing X A) where
  obj := F.obj
  map i := F.map i
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom (F.map_id U) s
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom (F.map_comp i j) s

variable (F : modules X A)

def additive : TopCat.Sheaf AddCommGrpCat.{u} X :=
  ⟨(assemble F.obj).presheaf, (isSheaf_iff (assemble F.obj)).mp F.property⟩

def extend : SheafOfModules.{u} R :=
  PresheafOfModules.sheafify α (M₀ := assemble F.obj) (A := additive F) (𝟙 _)

def unit : assemble F.obj ⟶
    (PresheafOfModules.restrictScalars α).obj (extend α F).val :=
  PresheafOfModules.toSheafify α (M₀ := assemble F.obj) (A := additive F) (𝟙 _)

theorem unit_apply (U : (Opens X)ᵒᵖ) (s : F.obj.obj U) :
    (show F.obj.obj U from (unit α F).app U s) = s :=
  rfl

end ANNS.ChapterII.SheafModules.ConstantRing
