module

public import ANNS.ChapterIII.FiberTwistDescent

/-! # ANNS III.2.206–209. Reading and writing the coordinates of a module cochain -/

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

def HolPairs (U : I → Opens X) (l : I → I → X → ℂ) : Prop :=
  ∀ i j x, x ∈ U i → x ∈ U j → B.Good (l i j) x

def writeZero (h : Hol B U s) : Cochains M U 0 :=
  CechOne.vertices (underlying M) U
    (fun i => vec (b i) le_rfl (B.ofGood (U i) (s i) (h i)))

def writeOne (h : HolPairs B U l) : Cochains M U 1 :=
  CechOne.pairs (underlying M) U
    (fun i j => vec (b i) inf_le_left
      (B.ofGood (U i ⊓ U j) (l i j) (fun x hx => h i j x hx.1 hx.2)))

theorem writeZero_eval (h : Hol B U s) (x : U i) :
    zeroValues B b (writeZero B b h) i x.val = s i x := by
  rw [zero_value]
  unfold zeroCoord component writeZero
  rw [CechOne.vertices_apply,res_id,val_vec,ComplexGeometry.Atlas.value (A := B)]
  rfl

theorem writeOne_eval (h : HolPairs B U l) (x : ↥(U i ⊓ U j)) :
    oneValues B b (writeOne B b h) (i,j) x.val = l i j x := by
  rw [one_value]
  unfold oneCoord UedaEstimate.Bundle.overlap writeOne
  rw [CechOne.pairs_apply,res_id,val_vec,ComplexGeometry.Atlas.value (A := B)]
  rfl

theorem value_ext (e : Frame M (U i)) (hi : W ≤ U i) {v w : sec M W}
    (h : ∀ x : W, B.object.value x (val e hi v) = B.object.value x (val e hi w)) :
    v = w := by
  have t : val e hi v = val e hi w := by
    apply Subtype.ext
    funext x
    specialize h x
    rwa [ComplexGeometry.Atlas.value (A := B),ComplexGeometry.Atlas.value (A := B)] at h
  exact (vec_val e hi v).symm.trans ((congrArg (vec e hi) t).trans (vec_val e hi w))

theorem one_ext {v w : Cochains M U 1}
    (h : ∀ i j (x : ↥(U i ⊓ U j)), oneValues B b v (i,j) x.val = oneValues B b w (i,j) x.val) :
    v = w := by
  apply CechOne.ext
  intro i j
  apply value_ext B (U := U) (b i) inf_le_left
  intro x
  simpa only [one_value] using h i j x

theorem one_sub (v w : Cochains M U 1) (x : ↥(U i ⊓ U j)) :
    oneValues B b (v-w) (i,j) x.val = oneValues B b v (i,j) x.val - oneValues B b w (i,j) x.val := by
  rw [one_value,one_value,one_value]
  unfold oneCoord UedaEstimate.Bundle.overlap edge part
  simp only [Pi.sub_apply,map_sub]

end ANNS.ChapterIII.FiberExpansion.Twist

