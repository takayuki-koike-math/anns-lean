module

public import ANNS.ChapterII.ConstantModulesAbelian

/-! # ANNS II.3.58, II.3.66. An explicit additive sheaf with a fixed copy of the integer ring, in every universe. -/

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
open FunctionRegularity
variable {X : TopCat.{u}} {A : Type u} [Ring A] (e : A ≃+* ℤ)

def zmodule : AddCommGrpCat.{u} ⥤ ModuleCat.{u} ℤ where
  obj B := ModuleCat.of ℤ B
  map f := ModuleCat.ofHom f.hom.toIntLinearMap
  map_id _ := rfl
  map_comp _ _ := rfl

def withAction : AddCommGrpCat.{u} ⥤ ModuleCat.{u} A :=
  zmodule ⋙ ModuleCat.restrictScalars e.toRingHom

def withScalars : TopCat.Sheaf AddCommGrpCat.{u} X ⥤ modules X A where
  obj F := ⟨F.obj ⋙ withAction e,(TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (X := X)
    (forget₂ (ModuleCat A) AddCommGrpCat) _).mpr F.property⟩
  map f := ⟨CategoryTheory.Functor.whiskerRight f.hom (withAction e)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

abbrev forgetAction (X : TopCat.{u}) (A : Type u) [Ring A] :
    modules X A ⥤ TopCat.Sheaf AddCommGrpCat.{u} X :=
  sheafCompose (Opens.grothendieckTopology X) (forget₂ (ModuleCat.{u} A) AddCommGrpCat)

theorem action_forget : withScalars (X := X) e ⋙ forgetAction X A = 𝟭 _ := rfl

include e in
theorem module_forget : (forget₂ (ModuleCat.{u} A) AddCommGrpCat).IsEquivalence := by
  let G := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv e.symm).functor
  exact (inferInstance : (G ⋙ forget₂ (ModuleCat.{u} ℤ) AddCommGrpCat).IsEquivalence)

include e in
theorem fixed_forget : (forgetAction X A).IsEquivalence := by
  have := module_forget e
  have : (forgetAction X A).EssSurj :=
    ⟨fun F ↦ ⟨(withScalars e).obj F,⟨Iso.refl F⟩⟩⟩
  exact { }

end ANNS.ChapterII.SheafModules.ConstantRing
