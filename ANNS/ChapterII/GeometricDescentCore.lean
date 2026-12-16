module

public import ANNS.ChapterII.GeometricDescentValues

/-! # ANNS II.3.103. An honest vector bundle from the transition matrices of the sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricDescent

open Modules Descent Descent.Frame RankDescent BundleSections
open InternalHom (space)
open Filter Topology Matrix Bundle
open scoped Manifold ContDiff Classical
variable {S : TopCat.{0}} {B : Functions S} {U T D : Opens S} {r s : ℕ}

open CousinData.Vector (Model asOperator vectorCore)
variable (A : Cocycle (space B) r)

theorem evaluate_g (i j : A.I) (h : T ≤ A.U i) (k : T ≤ A.U j) (x : T) :
    evaluate B x (A.g i j h k) = evaluateOn B (A.matrix i j) x.val := by
  rw [evaluateOn_mem _ (show x.val ∈ A.U i ⊓ A.U j from ⟨h x.property,k x.property⟩)]
  exact evaluate_res _ _ _

def cocycle : CousinData.Cocycle A.I S (CousinData.Vector.GLr r) where
  U i := A.U i
  isOpen_U i := (A.U i).isOpen
  cover x := Opens.mem_iSup.mp (show x ∈ iSup A.U by rw [A.cover]; trivial)
  transition i j := evaluateOn B (A.matrix i j)
  continuousOn_transition i j := continuousOn_evaluateOn _
  cocycle i j k x hi hj hk := by
    let T : Opens S := A.U i ⊓ A.U j ⊓ A.U k
    let y : T := ⟨x,⟨hi,hj⟩,hk⟩
    let a : T ≤ A.U i := inf_le_left.trans inf_le_left
    let b : T ≤ A.U j := inf_le_left.trans inf_le_right
    let c : T ≤ A.U k := inf_le_right
    have e := congrArg (evaluate B y) (A.g_mul i j k a b c)
    rw [map_mul,evaluate_g,evaluate_g,evaluate_g] at e
    exact e

abbrev core : VectorBundleCore ℂ S (Model r) A.I := vectorCore (cocycle A)

abbrev Fiber := (core A).Fiber

instance normed (x : S) : NormedAddCommGroup (Fiber A x) :=
  inferInstanceAs (NormedAddCommGroup (Model r))

instance complexNormed (x : S) : NormedSpace ℂ (Fiber A x) :=
  inferInstanceAs (NormedSpace ℂ (Model r))

instance realNormed (x : S) : NormedSpace ℝ (Fiber A x) :=
  inferInstanceAs (NormedSpace ℝ (Model r))

instance tower (x : S) : IsScalarTower ℝ ℂ (Fiber A x) :=
  inferInstanceAs (IsScalarTower ℝ ℂ (Model r))

instance realBundle : VectorBundle ℝ (Model r) (Fiber A) :=
  ANNS.ComplexBundle.realVectorBundle

theorem rank (x : S) : Module.finrank ℂ (Fiber A x) = r :=
  Module.finrank_fin_fun ℂ

theorem change (i j : A.I) (x : S) (hi : x ∈ A.U i) (hj : x ∈ A.U j) (v : Model r) :
    (((core A).localTriv j).coordChangeL ℂ ((core A).localTriv i) x) v =
      (evaluateOn B (A.matrix i j) x).val *ᵥ v :=
  (core A).localTriv_coordChange_eq j i ⟨hj,hi⟩ v

end ANNS.ChapterII.Ringed.GeometricDescent
