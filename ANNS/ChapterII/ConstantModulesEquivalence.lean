module

public import ANNS.ChapterII.ConstantModulesExtend
public import ANNS.ChapterII.ConstantModulesForget

/-! # ANNS II.3.58, II.3.66. The category equivalence for a locally bijective map from the constant presheaf. -/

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

variable (F : modules X A)

def unitHom : F ⟶ (functor α).obj (extend α F) :=
  ⟨ofHom (unit α F)⟩

theorem unitHom_apply (U : (Opens X)ᵒᵖ) (s : F.obj.obj U) :
    (show F.obj.obj U from (unitHom α F).hom.app U s) = s := rfl

def unitComponent (U : (Opens X)ᵒᵖ) :
    F.obj.obj U ≅ ((functor α).obj (extend α F)).obj.obj U :=
  (LinearEquiv.ofBijective ((unitHom α F).hom.app U).hom
    ⟨fun _ _ h ↦ h,fun x ↦ ⟨x,rfl⟩⟩).toModuleIso

def underlyingIso : F.obj ≅ ((functor α).obj (extend α F)).obj :=
  NatIso.ofComponents (unitComponent α F)
    (fun f ↦ (unitHom α F).hom.naturality f)

def extendIso : F ≅ (functor α).obj (extend α F) where
  hom := ⟨(underlyingIso α F).hom⟩
  inv := ⟨(underlyingIso α F).inv⟩
  hom_inv_id := Sheaf.hom_ext (underlyingIso α F).hom_inv_id
  inv_hom_id := Sheaf.hom_ext (underlyingIso α F).inv_hom_id

instance essentiallySurjective : (functor α).EssSurj where
  mem_essImage F := ⟨extend α F,⟨(extendIso α F).symm⟩⟩

instance equivalenceFunctor : (functor α).IsEquivalence where

def equivalence : SheafOfModules.{u} R ≌ modules X A :=
  (functor α).asEquivalence

end ANNS.ChapterII.SheafModules.ConstantRing
