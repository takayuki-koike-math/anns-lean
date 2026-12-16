module

public import ANNS.ChapterII.FramePullbackTransition
public import ANNS.ChapterII.CechBaseFunctor

/-! # ANNS II.3.99, II.3.103–104. The map of sheaves of units and the pulled Čech edges. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.FramePullback

open Modules Descent Descent.Frame RankDescent PullbackStalk Twist.LocalCoordinates
open scoped TensorProduct Classical
universe u
variable {X Y : RingedSpace.{u}} (f : X ⟶ Y)
    {M N : Modules.Mod Y} {U V T D : Opens Y} {W : Opens X} {r s : ℕ}
    {I : Type u} [Fintype I]

open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext

def unitsAt (T : Opens Y) :
    (units Y).obj.obj (op T) →+ (units X).obj.obj (op (preimage f T)) where
  toFun z := (unitSection X _).symm (Additive.ofMul (Units.map
    (ringMap f T).toMonoidHom ((unitSection Y T) z).toMul))
  map_zero' := by
    apply (unitSection X _).injective
    apply Additive.toMul.injective
    exact Units.ext (map_one (ringMap f T))
  map_add' z w := by
    apply (unitSection X _).injective
    apply Additive.toMul.injective
    exact Units.ext (map_mul (ringMap f T) _ _)

def onUnits : units Y ⟶ (BaseMap.push f.hom.base).obj (units X) where
  hom := {
    app U := AddCommGrpCat.ofHom (unitsAt f U.unop)
    naturality := by
      intro A B i
      apply ConcreteCategory.hom_ext
      intro z
      apply (unitSection X (preimage f B.unop)).injective
      apply Additive.toMul.injective
      exact Units.ext (ringMap_res f i.unop.le ((unitSection Y A.unop) z).toMul.val) }

theorem onUnits_value (z : (units Y).obj.obj (op T)) :
    ((unitSection X _) ((onUnits f).hom.app (op T) z)).toMul.val =
      ringMap f T ((unitSection Y T) z).toMul.val := rfl

theorem onUnits_edges (b : Frames M 1) :
    BaseMap.onC f.hom.base (onUnits f) b.U 1 b.line.a = (frames f b).line.a := by
  funext t
  apply (unitSection X _).injective
  apply Additive.toMul.injective
  exact Units.ext (line f b (t 0) (t 1) (T := meet b.U t)
    (fun _ hx ↦ hx 0) (fun _ hx ↦ hx 1)).symm

end ANNS.ChapterII.Ringed.FramePullback
