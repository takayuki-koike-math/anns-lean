module

public import ANNS.ChapterIII.UnitaryConjugateOperators

/-! # ANNS III.2.124. Simultaneously orthonormal local dual frames over a common coordinate chart -/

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

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

variable {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (TotalSpace (H r) W)]
variable {P} {Q : Presentation A W r}
open scoped ComplexConjugate ComplexOrder Matrix
set_option maxRecDepth 6000
set_option maxHeartbeats 1850000
set_option backward.defeqAttrib.useBackward true

namespace Partners
variable (B : Partners P Q)

open Hodge Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open MeasureTheory HodgeVolume
variable {b : A.Pure n} (g : Fundamental.Metric b)
open IsUnitaryFlat
set_option maxRecDepth 7400
set_option maxHeartbeats 2600000
variable (u : P.IsUnitaryFlat) (w : Q.IsUnitaryFlat) (h : P.Metric) (m : Q.Metric)


theorem paired_frame {i : P.I} {j : Q.I} (hi : x ∈ P.U i)
    (e : ∀ (w : W x) (v : V x), Q.read j x w ⬝ᵥ P.read i x v = B.pair x w v)
    (v : W x) : Q.read j x v = (B.frame (P.localFrame i)).read x v := by
  funext l
  rw [B.frame_read _ hi,← e,P.write_localFrame hi,P.read_write hi]
  simp

theorem simultaneous (x : X) :
    ∃ a : P.Display, x ∈ a.base ∧ u.metric.M a = 1 ∧
      w.metric.M (B.display a) = 1 := by
  obtain ⟨i,j,hi,hj,he⟩ := B.local_pair x
  let d := patch P i x
  let c : P.Display := { d with
    base := d.base ⊓ Q.U j
    source := fun _ hx ↦ d.source hx.1
    valid := le_trans inf_le_left d.valid }
  let a := adapted c i
  refine ⟨a,⟨⟨⟨A.mem x,hi⟩,hj⟩,hi⟩,u.identity_matrix c i,?_⟩
  apply functions_ext
  intro z
  rw [map_one]
  apply Matrix.ext
  intro k l
  rw [w.metric.M_value]
  let y := a.e.symm z.val
  have hy : y ∈ a.base := a.from_domain z.property
  have hyi : y ∈ P.U i := hy.2
  have hyj : y ∈ Q.U j := hy.1.2
  let F := B.frame (P.localFrame i)
  change w.metric.form y (F.write y (Pi.single l 1)) (F.write y (Pi.single k 1)) = _
  rw [w.orthonormal j hyj,B.paired_frame hyi (he y hyi hyj),
    B.paired_frame hyi (he y hyi hyj)]
  change OneOne.h 1 (F.read y _) (F.read y _) = _
  rw [F.read_write hyi,F.read_write hyi,OneOne.h_matrix,Matrix.one_mulVec]
  simp [dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm]

end Partners

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
