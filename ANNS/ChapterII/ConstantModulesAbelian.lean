module

public import ANNS.ChapterII.ConstantModulesCases

/-! # ANNS II.3.58, II.3.66. The usual forgetful functor over locally constant integers is an equivalence. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.SheafModules.ConstantRing

open FunctionRegularity

variable (X : TopCat.{0})

abbrev forgetInt : modules X ℤ ⥤ TopCat.Sheaf AddCommGrpCat.{0} X :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat)

theorem int_forget :
    (integerEquivalence X).functor ⋙ forgetInt X = toTopSheaf (integers X).sheaf :=
  rfl

def withInt (F : TopCat.Sheaf AddCommGrpCat.{0} X) : modules X ℤ := by
  let P : (Opens X)ᵒᵖ ⥤ ModuleCat ℤ :=
    { obj := fun U ↦ ModuleCat.of ℤ (F.obj.obj U)
      map := fun i ↦ ModuleCat.ofHom (F.obj.map i).hom.toIntLinearMap
      map_id := fun U ↦ ConcreteCategory.hom_ext _ _ (fun x ↦
        ConcreteCategory.congr_hom (F.obj.map_id U) x)
      map_comp := fun i j ↦ ConcreteCategory.hom_ext _ _ (fun x ↦
        ConcreteCategory.congr_hom (F.obj.map_comp i j) x) }
  exact ⟨P,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (X := X)
    (forget₂ (ModuleCat ℤ) AddCommGrpCat) P).mpr F.property⟩

instance forgetIntEssSurj : (forgetInt X).EssSurj where
  mem_essImage F := ⟨withInt X F,⟨Iso.refl F⟩⟩

instance forgetIntEquivalence : (forgetInt X).IsEquivalence where

def abelianEquivalence : SheafOfModules.{0} (integers X).sheaf ≌ TopCat.Sheaf AddCommGrpCat.{0} X :=
  (integerEquivalence X).trans (forgetInt X).asEquivalence

theorem abelian_functor :
    (abelianEquivalence X).functor = toTopSheaf (integers X).sheaf := rfl

theorem isEquivalence : (toTopSheaf (integers X).sheaf).IsEquivalence := by
  rw [← abelian_functor]
  infer_instance

end ANNS.ChapterII.SheafModules.ConstantRing
