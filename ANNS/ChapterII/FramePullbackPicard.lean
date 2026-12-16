module

public import ANNS.ChapterII.FramePullbackUnits

/-! # ANNS II.3.99, II.3.103–104. The Čech map of sheaves of units classifies the actual pullback of an invertible module. -/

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

def picMap : Pic Y →+ Pic X :=
  (remark_3_104 X).symm.toAddMonoidHom.comp
    ((BaseMap.pullGlobal f.hom.base (onUnits f) 1).hom.comp
      (remark_3_104 Y).toAddMonoidHom)

theorem natural (p : Pic Y) :
    remark_3_104 X (picMap f p) =
      BaseMap.pullGlobal f.hom.base (onUnits f) 1 (remark_3_104 Y p) :=
  (remark_3_104 X).apply_symm_apply _

theorem pull_edges (b : Frames M 1) :
    BaseMap.pullGlobal f.hom.base (onUnits f) 1 b.line.atlas.cech =
      (frames f b).line.atlas.cech := by
  rw [Atlas.cech,Atlas.cech,BaseMap.pullGlobal_leg,BaseMap.cl_onC]
  exact congrArg (leg (units X).obj 1 (frames f b).line.total)
    (cl_eq_mk _ _ _ _ (onUnits_edges f b))

theorem picMap_apply (h : Modules.Invertible M) :
    picMap f (lineClass M h) = lineClass ((inverse f).obj M) (invertible f h) := by
  let b := Frames.ofRank h
  apply (remark_3_104 X).injective
  rw [natural,remark_3_104_apply h b.line,remark_3_104_apply _ (frames f b).line,pull_edges]

theorem picMap_id (p : Pic X) : picMap (𝟙 X) p = p := by
  apply (remark_3_104 X).injective
  rw [natural]
  have h : onUnits (𝟙 X) = BaseMap.identity (units X) := by
    ext U z
    apply (unitSection X U.unop).injective
    exact Additive.toMul.injective (Units.ext rfl)
  rw [h]
  exact BaseMap.pullGlobal_id _

theorem picMap_comp {Z : RingedSpace.{u}} (g : Y ⟶ Z) (p : Pic Z) :
    picMap (f ≫ g) p = picMap f (picMap g p) := by
  apply (remark_3_104 X).injective
  rw [natural,natural,natural]
  have h : onUnits (f ≫ g) =
      BaseMap.compose g.hom.base (onUnits g) f.hom.base (onUnits f) := by
    ext U z
    apply (unitSection X _).injective
    exact Additive.toMul.injective (Units.ext rfl)
  rw [h]
  exact BaseMap.pullGlobal_comp _ _ _ _ _

end ANNS.ChapterII.Ringed.FramePullback
