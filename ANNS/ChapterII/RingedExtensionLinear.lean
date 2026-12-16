module

public import ANNS.ChapterII.RingedExtensionFunctor
public import ANNS.ChapterII.RingedInverseHom

/-! # II.3.107. Extension-restriction of scalars on presheaves -/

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

variable (N : Mod X)

abbrev n (U : (Opens X)ᵒᵖ) : ModuleCat.{u} (S X U) := N.val.obj U

abbrev eqv (U : (Opens X)ᵒᵖ) :=
  (ModuleCat.extendRestrictScalarsAdj (beta f U)).homEquiv (sections f M U) (n N U)

variable {M N}

def toRes (a : presheaf f M ⟶ N.val) : M ⟶ Inverse.res f N where
  val := {
    app V := eqv f M N V (a.app V)
    naturality := by
      intro U V k
      ext x
      let z : obj f M U := (1 : S X U) ⊗ₜ[R f U,beta f U] (show sections f M U from x)
      have he := PresheafOfModules.naturality_apply a k z
      change a.app V (restrict f M k
        ((1 : S X U) ⊗ₜ[R f U,beta f U] (show sections f M U from x))) = _ at he
      rw [restrict_tmul] at he
      have ho : X.presheaf.map k (1 : S X U) = 1 := (X.presheaf.map k).hom.map_one
      rw [ho] at he
      exact he }

def atOpen (a : M ⟶ Inverse.res f N) (U : (Opens X)ᵒᵖ) : obj f M U ⟶ n N U :=
  (eqv f M N U).symm (a.val.app U)

theorem atOpen_tmul (a : M ⟶ Inverse.res f N) (U : (Opens X)ᵒᵖ)
    (s : S X U) (x : sections f M U) :
    atOpen f a U (s ⊗ₜ[R f U,beta f U] x) = s • (show n N U from a.val.app U x) := rfl

theorem atOpen_nat (a : M ⟶ Inverse.res f N) (k : U ⟶ V) (x : obj f M U) :
    atOpen f a V (restrict f M k x) =
      (show n N V from N.val.map k (atOpen f a U x)) := by
  let _ := (beta f U).toAlgebra
  change S X U ⊗[R f U] sections f M U at x
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
      erw [restrict_tmul,atOpen_tmul,atOpen_tmul]
      have he := PresheafOfModules.naturality_apply a.val k m
      exact (congrArg (fun z : n N V ↦ X.presheaf.map k s • z) he).trans
        (N.val.map_smul k s (a.val.app U m)).symm
  | add x y hx hy =>
      erw [restrict_add,map_add,hx,hy,map_add,map_add]

def fromRes (a : M ⟶ Inverse.res f N) : presheaf f M ⟶ N.val where
  app U := atOpen f a U
  naturality := by
    intro U V k
    ext x
    exact atOpen_nat f a k x

def preHom (M : Mod (sourceRinged f)) (N : Mod X) :
    (presheaf f M ⟶ N.val) ≃ (M ⟶ Inverse.res f N) where
  toFun := toRes f
  invFun := fromRes f
  left_inv a := by
    ext U x
    exact ConcreteCategory.congr_hom ((eqv f M N U).symm_apply_apply (a.app U)) x
  right_inv a := by
    ext U x
    exact ConcreteCategory.congr_hom ((eqv f M N U).apply_symm_apply (a.val.app U)) x

end Extension
end Modules
end ANNS.ChapterII.Ringed
