module

public import ANNS.ChapterII.PointFiberBaseChange

/-! # ANNS II.3.98, II.3.107, II.3.110. Adjunction with skyscraper sheaves and preservation of colimits. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.PointFiber

open Modules Descent Descent.Frame RankDescent Twist.LocalCoordinates TensorStalk
open scoped TensorProduct
attribute [local instance] fiberModule
variable {S : LocRingSpC} (y : S.space) {M N : Modules.Mod S.space.toRingedSpace} (g : M ⟶ N)

abbrev extend := ModuleCat.extendScalars.{0,0,0} (S.germValue y)

def extensionIso : functor y ≅ point y ⋙ extend y := by
  let := scalarAlgebra y
  refine NatIso.ofComponents (fun M ↦ (tensorLinear y M).toModuleIso) ?_
  intro A B b
  apply ConcreteCategory.hom_ext
  intro z
  exact tensorLinear_map y b z

abbrev sky := ModuleCat.restrictScalars.{0} (S.germValue y) ⋙ Sky.functor y

def adjunction : functor y ⊣ sky y :=
  Adjunction.ofNatIsoLeft
    ((Sky.adjunction y).comp (ModuleCat.extendRestrictScalarsAdj.{0} (S.germValue y)))
    (extensionIso y).symm

theorem preserves_colimits : PreservesColimits (functor y) := by
  let := (adjunction y).isLeftAdjoint
  infer_instance

end ANNS.ChapterII.Ringed.PointFiber
