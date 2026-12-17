module

public import ANNS.ChapterIII.BundleHolSections

/-! # ANNS III.2.11–12. The actual transition in (142) is evaluation of the section cocycle -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open BundleSections RankDescent ANNS.ChapterII.Ringed.Descent.Frame

def transition (i j : P.I) : X → ComplexGL r :=
  evaluateOn A.functions (P.frames.transition.matrix i j)

theorem transition_apply {i j : P.I} (hi : x ∈ P.U i) (hj : x ∈ P.U j) (v : H r) :
    (P.transition i j x).val *ᵥ v = P.read i x (P.write j x v) := by
  let T := P.U i ⊓ P.U j
  let y : T := ⟨x,hi,hj⟩
  let a := (P.basis j).constantSection (T := T) inf_le_right v
  let h : T ≤ P.frames.U i := inf_le_left
  let k : T ≤ P.frames.U j := inf_le_right
  have hv : atPoint A.functions y ∘ (P.frames.e j).coord k a = v := P.read_write hj v
  unfold transition
  rw [← evaluate_g P.frames.transition i j h k y]
  exact (congrArg (fun w ↦ (evaluate A.functions y
    (P.frames.transition.g i j h k)).val *ᵥ w) hv.symm).trans
    ((funext (fun p ↦ (atPoint A.functions y).map_mulVec
      (P.frames.transition.g i j h k).val ((P.frames.e j).coord k a) p)).symm.trans
        (congrArg (fun w ↦ atPoint A.functions y ∘ w) (P.frames.transition_coord i j h k a)))

theorem e_write {i : P.I} (hi : x ∈ P.U i) (v : H r) :
    P.e i ⟨x,P.write i x v⟩ = (x,v) :=
  Prod.ext ((P.e i).proj_toFun _ ((P.e i).mem_source.mpr hi))
    ((P.read_apply hi _).symm.trans (P.read_write hi _))

theorem inverse_write {i : P.I} (hi : x ∈ P.U i) (v : H r) :
    (P.e i).toOpenPartialHomeomorph.symm (x,v) = ⟨x,P.write i x v⟩ := by
  exact (congrArg (P.e i).toOpenPartialHomeomorph.symm (P.e_write hi v).symm).trans
    ((P.e i).toOpenPartialHomeomorph.left_inv ((P.e i).mem_source.mpr hi))

def toAtlas : CousinData.Atlas P.I X (TotalSpace (H r) V)
    (ComplexGL r) (H r) (π (H r) V) where
  trivialization := P.e
  cover := P.cover
  transition := P.transition
  continuousOn_transition i j := continuousOn_evaluateOn _
  transition_formula i j x hi hj v := by
    rw [P.inverse_write (i := j) hj]
    exact Prod.ext ((P.e i).proj_toFun _ ((P.e i).mem_source.mpr hi))
      ((P.read_apply (i := i) hi _).symm.trans (P.transition_apply (i := i) (j := j) hi hj v).symm)

theorem holomorphic : Holomorphic A P.total P.toAtlas := P.hol

theorem transitions : Transitions A P.toAtlas := P.holomorphic.transitions

theorem regular_cocycle : GeometricDescent.IsRegular P.toAtlas.cocycle A.functions :=
  transitions_iff.mp P.transitions

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
