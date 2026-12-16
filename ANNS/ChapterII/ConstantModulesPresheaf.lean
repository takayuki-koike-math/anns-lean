module

public import ANNS.ChapterII.RestrictCoeffsAcyclic
public import ANNS.ChapterII.LocallyConstantScalars
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafify

/-! # ANNS II.3.58, II.3.66. Modules over the constant presheaf as ordinary module-valued presheaves. -/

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

abbrev constRing (X : TopCat.{u}) (A : Type u) [Ring A] :=
  (CategoryTheory.Functor.const (Opens X)ᵒᵖ).obj (RingCat.of A)

abbrev modules (X : TopCat.{u}) (A : Type u) [Ring A] :=
  Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} A)

variable (M N : PresheafOfModules.{u} (constRing X A))

def presheaf : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} A where
  obj U := M.obj U
  map i := M.map i
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom (M.map_id U) s
  map_comp i j := by
    apply ConcreteCategory.hom_ext
    intro s
    exact M.map_comp_apply i j s

theorem isSheaf_iff :
    Presheaf.IsSheaf (Opens.grothendieckTopology X) (presheaf M) ↔
      Presheaf.IsSheaf (Opens.grothendieckTopology X) M.presheaf :=
  TopCat.Presheaf.isSheaf_iff_isSheaf_comp' (X := X)
    (forget₂ (ModuleCat.{u} A) AddCommGrpCat) (presheaf M)

variable {M N}

def ofHom (f : M ⟶ N) : presheaf M ⟶ presheaf N where
  app := f.app
  naturality _ _ i := by
    apply ConcreteCategory.hom_ext
    intro s
    exact PresheafOfModules.naturality_apply f i s

def toHom (f : presheaf M ⟶ presheaf N) : M ⟶ N where
  app := f.app
  naturality {_ _} i := by
    apply ConcreteCategory.hom_ext
    intro s
    exact ConcreteCategory.congr_hom (f.naturality i) s

def homEquiv (M N : PresheafOfModules.{u} (constRing X A)) :
    (M ⟶ N) ≃ (presheaf M ⟶ presheaf N) where
  toFun := ofHom
  invFun := toHom
  left_inv _ := rfl
  right_inv _ := rfl

end ANNS.ChapterII.SheafModules.ConstantRing
