module

public import ANNS.ChapterI.TorusCovering

/-! # ANNS III.2.129. Fundamental groups of binary products -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology Topology Set Function
open scoped ContinuousMap Classical
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open CategoryTheory

def productLoops (x : X) (y : Y) : Pi1 (X × Y) (x,y) ≃* (Pi1 X x × Pi1 Y y) where
  toFun a := (induced .fst (x,y) a,induced .snd (x,y) a)
  invFun a := MulOpposite.op (.of (Path.Homotopic.prod a.1.unop.asHom a.2.unop.asHom))
  left_inv a := by
    apply MulOpposite.unop_injective
    apply End.ext
    exact Path.Homotopic.prod_projLeft_projRight a.unop.asHom
  right_inv a := by
    apply Prod.ext
    · apply MulOpposite.unop_injective
      apply End.ext
      exact Path.Homotopic.projLeft_prod a.1.unop.asHom a.2.unop.asHom
    · apply MulOpposite.unop_injective
      apply End.ext
      exact Path.Homotopic.projRight_prod a.1.unop.asHom a.2.unop.asHom
  map_mul' a b := Prod.ext ((induced .fst (x,y)).map_mul a b) ((induced .snd (x,y)).map_mul a b)

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
