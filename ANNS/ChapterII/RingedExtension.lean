module

public import ANNS.ChapterII.RingedInverseFunctor

/-! # II.3.107. Extension of scalars as a presheaf tensor product -/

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

abbrev R (U : (Opens X)ᵒᵖ) := (sourceRinged f).presheaf.obj U
abbrev S (X : RingedSpace.{u}) (U : (Opens X)ᵒᵖ) := X.presheaf.obj U

def beta (U : (Opens X)ᵒᵖ) : R f U →+* S X U :=
  ((adjointSharp f).hom.app U).hom

abbrev sections (U : (Opens X)ᵒᵖ) : ModuleCat.{u} (R f U) := M.val.obj U

abbrev obj (U : (Opens X)ᵒᵖ) := (ModuleCat.extendScalars (beta f U)).obj (sections f M U)

abbrev pair : pre (sourceRinged f) :=
  (underlying (sourceRinged f)).obj (asModule f) ⊗ (underlying (sourceRinged f)).obj M

def restrict (k : U ⟶ V) (x : obj f M U) : obj f M V :=
  (pair f M).map k x

theorem restrict_add (k : U ⟶ V) (x y : obj f M U) :
    restrict f M k (x + y) = restrict f M k x + restrict f M k y :=
  ((pair f M).map k).hom.map_add x y

theorem restrict_tmul (k : U ⟶ V) (s : S X U) (x : sections f M U) :
    restrict f M k (s ⊗ₜ[R f U,beta f U] x) =
      (X.presheaf.map k s) ⊗ₜ[R f V,beta f V] (show sections f M V from M.val.map k x) := rfl

theorem restrict_smul (k : U ⟶ V) (r : S X U) (x : obj f M U) :
    restrict f M k (r • x) = (X.presheaf.map k r) • restrict f M k x := by
  let _ := (beta f U).toAlgebra
  change S X U ⊗[R f U] sections f M U at x
  induction x using TensorProduct.inductionOn with
  | tmul s x =>
      change restrict f M k ((r*s) ⊗ₜ[R f U,beta f U] x) =
        (X.presheaf.map k r) • restrict f M k (s ⊗ₜ[R f U,beta f U] x)
      rw [restrict_tmul,restrict_tmul]
      change ((X.presheaf.map k).hom (r*s)) ⊗ₜ[R f V,beta f V] _ = _
      rw [map_mul]
      rfl
  | add x y hx hy => erw [smul_add,restrict_add,restrict_add,hx,hy,smul_add]

def presheaf : pre X := by
  letI (U : (Opens X)ᵒᵖ) : Module ((ring X).obj.obj U) ((pair f M).presheaf.obj U) :=
    (obj f M U).isModule
  exact PresheafOfModules.ofPresheaf (R := (ring X).obj) (pair f M).presheaf (fun {_ _} k ↦ restrict_smul f M k)

end Extension
end Modules
end ANNS.ChapterII.Ringed
