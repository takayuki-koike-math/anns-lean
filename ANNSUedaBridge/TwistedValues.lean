module

public import ANNS.ChapterIII.FiberBaseFirst
public import ANNS.ChapterIII.FiberTwistBoundary
public import ANNS.ChapterIII.FiberPlaneLeray

/-! # ANNS IV.3.7. Reading a Čech class in local line coordinates -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion
namespace PolynomialLift

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open UedaEstimate UedaEstimate.Bundle
variable {X : TopCat.{0}} {I : Type} {U : I → Opens X}
variable (B : ComplexGeometry.Atlas X) {a : Edges U Torus}
variable {M : Modules.Mod B.object.space.toRingedSpace}
variable (b : ∀ i, Frame M (U i))
variable {W : Opens X} {i j k : I} {s : I → X → ℂ} {l m : I → I → X → ℂ}

def read (z : Cochains M U 1) (i j : I) := oneValues B b z (i,j)

theorem hol (z : Cochains M U 1) : Twist.HolPairs B U (read B b z) := by
  intro i j x hi hj
  exact ComplexGeometry.Atlas.extend_good (A := B) (oneCoord b z i j) (show x ∈ U i ⊓ U j from ⟨hi,hj⟩)

theorem write_read (z : Cochains M U 1) : Twist.writeOne B b (hol B b z) = z := by
  apply Twist.one_ext B b
  intro i j x
  exact Twist.writeOne_eval B b (hol B b z) x

variable (hu : iSup U = ⊤) (p : Presents (R := B.object) b hu a)

include p in
theorem relation (z : Cochains M U 1) (c : d (underlying M) U 1 z = 0) :
    Twist.Relation a (read B b z) := by
  intro i j k x hi hj hk
  let W := U i ⊓ U j ⊓ U k
  let y : W := ⟨x,⟨hi,hj⟩,hk⟩
  have u : W ≤ U i := inf_le_left.trans inf_le_left
  have v : W ≤ U j := inf_le_left.trans inf_le_right
  have w : W ≤ U k := inf_le_right
  have t := (CechOne.closed_iff _).mp c i j k W u v w
  have s := congrArg (fun z => B.object.value y (val (b i) u z)) t
  dsimp only at s
  rw [map_zero,map_zero,map_add,map_sub,map_add,map_sub,
    scalar_change (b i) (b j) u v,map_mul,Twist.coeff_value B b hu p,
    Twist.edge_value B b,Twist.edge_value B b,Twist.edge_value B b] at s
  exact s

end PolynomialLift
end
end ANNS.ChapterIV.JetTopology
