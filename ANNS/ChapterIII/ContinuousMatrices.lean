module

public import ANNS.ChapterIII.SectionMatrices

/-! # ANNS III.2.58. Evaluation on overlaps gives a continuous vector bundle cocycle -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

def realize (X : LocRingSpC) {D : Opens X.space} (g : Mat X r D) (x : X.space) : LinearGroup r :=
  if h : x ∈ D then eval X (D := D) ⟨x,h⟩ g else 1

theorem realize_at (g : Mat X r D) (x : X.space) (hx : x ∈ D) :
    realize X g x = eval X (D := D) ⟨x,hx⟩ g := dite_eq_left hx

theorem continuous_eval (h : IsComplexSpace X) (g : Mat X r D) :
    Continuous (fun x : D ↦ eval X x g) := by
  apply Units.continuous_iff.mpr
  constructor
  · exact continuous_matrix fun i j ↦ ReducedFunctions.continuous_value h (U := D) (g.val i j)
  · change Continuous fun x : D ↦ ((eval X x g)⁻¹).val
    simp only [← map_inv]
    exact continuous_matrix fun i j ↦ ReducedFunctions.continuous_value h (U := D) (g.inv i j)

theorem continuous_realize (h : IsComplexSpace X) (g : Mat X r D) :
    ContinuousOn (realize X g) D := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_eval h g).congr fun x ↦ (realize_at g x.val x.property).symm

theorem eval_g (A : Data X r) (i j : A.I) (h : D ≤ A.U i) (k : D ≤ A.U j) (x : D) :
    eval X x (A.g i j h k) = realize X (A.matrix i j) x.val :=
  (eval_res (X := X) (le_inf h k) x (A.matrix i j)).trans
    (realize_at (X := X) (D := A.U i ⊓ A.U j) (A.matrix i j) x.val ⟨h x.property,k x.property⟩).symm

def pointwise (h : IsComplexSpace X) (A : Data X r) :
    CousinData.Cocycle A.I X.space (LinearGroup r) where
  U i := (A.U i).carrier
  isOpen_U i := (A.U i).isOpen
  cover x := Opens.mem_iSup.mp (show x ∈ iSup A.U by rw [A.cover]; trivial)
  transition i j := realize X (A.matrix i j)
  continuousOn_transition i j := continuous_realize h _
  cocycle i j k x hi hj hk := by
    let U := A.U i ⊓ A.U j ⊓ A.U k
    let y : U := ⟨x,⟨hi,hj⟩,hk⟩
    have e := congrArg (eval X y) (A.g_mul i j k (T := U)
      (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right) inf_le_right)
    rwa [map_mul,eval_g A,eval_g A,eval_g A] at e

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
