module

public import ANNS.ChapterII.RingedExtension

/-! # II.3.107. The extension functor and its underlying additive sheaf -/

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

variable {M} {N : Mod (sourceRinged f)}

abbrev g (a : M ⟶ N) (U : (Opens X)ᵒᵖ) : sections f M U ⟶ sections f N U :=
  a.val.app U

def preMap (a : M ⟶ N) : presheaf f M ⟶ presheaf f N :=
  let b : pair f M ⟶ pair f N :=
    ((underlying (sourceRinged f)).obj (asModule f)) ◁ a.val
  let k := (PresheafOfModules.toPresheaf (ring (sourceRinged f)).obj).map b
  PresheafOfModules.homMk k (by
    intro U r x
    exact ((ModuleCat.extendScalars (beta f U)).map (g f a U)).hom.map_smul r x)

theorem preMap_app (a : M ⟶ N) (U : (Opens X)ᵒᵖ) (x : obj f M U) :
    (preMap f a).app U x = (show (presheaf f N).obj U from
      (ModuleCat.extendScalars (beta f U)).map (g f a U) x) := rfl

def preFunctor : Mod (sourceRinged f) ⥤ pre X where
  obj := presheaf f
  map := preMap f
  map_id M := by
    ext U x
    exact ConcreteCategory.congr_hom ((ModuleCat.extendScalars (beta f U)).map_id
      (sections f M U)) x
  map_comp a b := by
    ext U x
    exact ConcreteCategory.congr_hom ((ModuleCat.extendScalars (beta f U)).map_comp
      (g f a U) (g f b U)) x

def extend : Mod (sourceRinged f) ⥤ Mod X := preFunctor f ⋙ sheafify X

def asTensor :
    tensor (asModule f) ⋙ ab (sourceRinged f) ≅ extend f ⋙ ab X :=
  Functor.isoWhiskerRight
    (Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (underlying (sourceRinged f))
        (BraidedCategory.tensorLeftIsoTensorRight
          ((underlying (sourceRinged f)).obj (asModule f))).symm)
      (sheafify (sourceRinged f))) (ab (sourceRinged f))

end Extension
end Modules
end ANNS.ChapterII.Ringed
