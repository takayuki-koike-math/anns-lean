module

public import ANNS.ChapterII.RingedExtensionLinear

/-! # II.3.107. The extension of scalars adjunction on sheaves of modules -/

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

namespace Extension
open MonoidalCategory
open scoped ChangeOfRings TensorProduct

variable (M : Mod (sourceRinged f)) {U V W : (Opens X)ᵒᵖ}

abbrev extAdj (X : RingedSpace.{u}) : sheafify X ⊣ underlying X :=
  PresheafOfModules.sheafificationAdjunction (𝟙 (ring X).obj)

def extHom (N : Mod X) : ((extend f).obj M ⟶ N) ≃ (M ⟶ Inverse.res f N) :=
  ((extAdj X).homEquiv (presheaf f M) N).trans (preHom f M N)

variable {M} {M' : Mod (sourceRinged f)} {N N' : Mod X}

theorem preHom_left (a : M' ⟶ M) (b : presheaf f M ⟶ N.val) :
    preHom f M' N (preMap f a ≫ b) = a ≫ preHom f M N b := by
  ext U x
  rfl

theorem extHom_left (a : M' ⟶ M) (b : (extend f).obj M ⟶ N) :
    extHom f M' N ((extend f).map a ≫ b) = a ≫ extHom f M N b := by
  unfold extHom
  rw [Equiv.trans_apply,Equiv.trans_apply]
  erw [Adjunction.homEquiv_naturality_left (extAdj X) (preMap f a)]
  exact preHom_left f _ _

theorem extHom_right (a : (extend f).obj M ⟶ N) (b : N ⟶ N') :
    extHom f M N' (a ≫ b) =
      extHom f M N a ≫ (SheafOfModules.restrictScalars (scalarMap f)).map b := by
  unfold extHom
  erw [Equiv.trans_apply,Equiv.trans_apply,Adjunction.homEquiv_naturality_right (extAdj X)]
  rfl

def extensionAdjunction : extend f ⊣ SheafOfModules.restrictScalars (scalarMap f) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := extHom f
    homEquiv_naturality_left_symm := by
      intro M' M N a b
      apply (extHom f M' N).injective
      rw [extHom_left,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    homEquiv_naturality_right := fun a b ↦ extHom_right f a b }

end Extension
end Modules
end ANNS.ChapterII.Ringed
