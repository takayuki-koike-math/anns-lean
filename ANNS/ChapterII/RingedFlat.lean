module

public import ANNS.ChapterII.RingedTensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-! # II.3.107. Exactness of pullback from flatness

We state the two comparison isomorphisms for the inverse image of modules explicitly.
Flatness applies to the actual structure sheaf with scalars restricted by the adjoint
of the structure map. Reflection of finite limits by the underlying abelian sheaf
and Proposition II.3.99 give the exactness argument.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Modules
open SheafOfModules
universe u

variable {X : RingedSpace.{u}}

variable {Y : RingedSpace.{u}} (f : X ⟶ Y)

abbrev sourceRinged : RingedSpace.{u} := definition_3_89 X.carrier
  ((TopCat.Sheaf.pullback CommRingCat f.hom.base).obj Y.sheaf)

def scalarMap : ring (sourceRinged f) ⟶ ring X :=
  (sheafCompose _ (forget₂ CommRingCat RingCat.{u})).map (adjointSharp f)

def asModule : Mod (sourceRinged f) :=
  (SheafOfModules.restrictScalars (scalarMap f)).obj (unit (ring X))

abbrev ab (X : RingedSpace.{u}) := SheafOfModules.toSheaf.{u} (ring X)

structure InverseComparison where
  image : Mod Y ⥤ Mod (sourceRinged f)
  imageIso : image ⋙ ab (sourceRinged f) ≅ ab Y ⋙ TopCat.Sheaf.pullback AddCommGrpCat.{u} f.hom.base
  tensorIso : (image ⋙ tensor (asModule f)) ⋙ ab (sourceRinged f) ≅ inverse f ⋙ ab X

theorem leftExact_image (D : InverseComparison f) : LeftExact D.image := by
  have h : PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f.hom.base) :=
    (proposition_3_99_i f).1
  let : PreservesFiniteLimits (D.image ⋙ ab (sourceRinged f)) :=
    preservesFiniteLimits_of_natIso D.imageIso.symm
  exact preservesFiniteLimits_of_reflects_of_preserves D.image (ab (sourceRinged f))

theorem proposition_3_107 (D : InverseComparison f) (h : Flat (asModule f)) :
    ExactFunctor (inverse f) := by
  refine ⟨?_, (proposition_3_99_iii f).2⟩
  let : PreservesFiniteLimits D.image := leftExact_image f D
  let : PreservesFiniteLimits (tensor (asModule f)) := h.1
  let : PreservesFiniteLimits (inverse f ⋙ ab X) := preservesFiniteLimits_of_natIso D.tensorIso
  exact preservesFiniteLimits_of_reflects_of_preserves (inverse f) (ab X)

end Modules
end ANNS.ChapterII.Ringed
