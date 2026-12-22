module

public import ANNS.ChapterIII.FiberTwistCoordinates

/-! # ANNS III.2.206–209. The three-term relation in the first frame on an arbitrary triple overlap -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2520000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Twist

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

theorem edge_value (t : Cochains M U 1) (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    B.object.value x (val (b i) hi (edge (underlying M).obj U t i j hi hj)) =
      oneValues B b t (i,j) x.val := by
  let w : W ≤ U i ⊓ U j := le_inf hi hj
  have r : resM w (UedaEstimate.Bundle.overlap t i j) = edge (underlying M).obj U t i j hi hj :=
    res_res (underlying M).obj _ _ _
  rw [← r,val_res,FlatLine.value_res (X := B.object)]
  exact (one_value B b t i j ⟨x.val,w x.property⟩).symm

variable (hu : iSup U = ⊤) (p : Presents (R := B.object) b hu a)

include p in
theorem coeff_value (hi : W ≤ U i) (hj : W ≤ U j) (x : W) :
    B.object.value x (coeff (b i) (b j) hi hj) = transition a i j x.val := by
  let w : W ≤ U i ⊓ U j := le_inf hi hj
  have e : resR w (factor b i j) = coeff (b i) (b j) hi hj := by
    unfold UedaEstimate.Bundle.factor coeff
    rw [← val_res,← vec_res,map_one]
  rw [← e,FlatLine.value_res (X := B.object)]
  exact presentation_value b hu p i j ⟨x.val,w x.property⟩

def Relation (a : Edges U Torus) (l : I → I → X → ℂ) : Prop :=
  ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
    transition a i j x * l j k x - l i k x + l i j x = 0

include p in
theorem closed (h : HolPairs B U l) (e : Relation a l) :
    d (underlying M) U 1 (writeOne B b h) = 0 := by
  apply (CechOne.closed_iff _).mpr
  intro i j k W hi hj hk
  apply value_ext B (U := U) (b i) hi
  intro x
  rw [map_zero,map_zero,map_add,map_sub,map_add,map_sub,
    scalar_change (b i) (b j) hi hj,map_mul,coeff_value B b hu p,
    edge_value B b,edge_value B b,edge_value B b]
  rw [writeOne_eval B b h (i := j) (j := k) ⟨x.val,hj x.property,hk x.property⟩,
    writeOne_eval B b h (i := i) (j := k) ⟨x.val,hi x.property,hk x.property⟩,
    writeOne_eval B b h (i := i) (j := j) ⟨x.val,hi x.property,hj x.property⟩]
  exact e i j k x (hi x.property) (hj x.property) (hk x.property)

end ANNS.ChapterIII.FiberExpansion.Twist

