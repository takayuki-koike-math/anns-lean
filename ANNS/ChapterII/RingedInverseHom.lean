module

public import ANNS.ChapterII.RingedInverseLinear

/-! # II.3.107. The inverse image adjunction with coefficients restricted to the inverse image ring -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2700000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}
variable {Y : RingedSpace.{u}} (f : X ⟶ Y)

namespace Inverse
variable (M : Mod Y) {T D : (Opens X)ᵒᵖ} {V W : (Opens Y)ᵒᵖ}

variable (N : Mod X)

def rawHom : (raw f M ⟶ target f N) ≃ (M ⟶ (direct f).obj N) where
  toFun := toPush f
  invFun := fromPush f
  left_inv a := by
    apply (PresheafOfModules.toPresheaf _).map_injective
    let e := ((L f).lanAdjunction AddCommGrpCat.{u}).homEquiv M.val.presheaf N.val.presheaf
    exact e.symm_apply_apply ((PresheafOfModules.toPresheaf _).map a)
  right_inv a := by
    ext V x
    exact from_unit f a V x

abbrev imageAdj :=
  PresheafOfModules.sheafificationAdjunction.{u} (J := J X) (R := ring (sourceRinged f)) (alpha f)

def imageHom : ((image f).obj M ⟶ res f N) ≃ (M ⟶ (direct f).obj N) :=
  ((imageAdj f).homEquiv (raw f M) (res f N)).trans (rawHom f M N)

variable {M N} {M' : Mod Y} {N' : Mod X}

theorem rawHom_left (a : M' ⟶ M) (b : raw f M ⟶ target f N) :
    rawHom f M' N (rawMap f a ≫ b) = a ≫ rawHom f M N b := by
  ext V x
  have h := NatTrans.congr_app ((L f).lanUnit.naturality
    ((PresheafOfModules.toPresheaf _).map a.val)) V
  exact congrArg (b.app ((L f).obj V)) (ConcreteCategory.congr_hom h.symm x)

theorem imageHom_left (a : M' ⟶ M) (b : (image f).obj M ⟶ res f N) :
    imageHom f M' N ((image f).map a ≫ b) = a ≫ imageHom f M N b := by
  unfold imageHom
  rw [Equiv.trans_apply,Equiv.trans_apply]
  erw [Adjunction.homEquiv_naturality_left (imageAdj f) (rawMap f a)]
  exact rawHom_left f _ _

theorem imageHom_right (a : (image f).obj M ⟶ res f N) (b : N ⟶ N') :
    imageHom f M N' (a ≫ (SheafOfModules.restrictScalars (scalarMap f)).map b) =
      imageHom f M N a ≫ (direct f).map b := by
  unfold imageHom
  erw [Equiv.trans_apply,Equiv.trans_apply,Adjunction.homEquiv_naturality_right (imageAdj f)]
  rfl

end Inverse
end Modules
end ANNS.ChapterII.Ringed
