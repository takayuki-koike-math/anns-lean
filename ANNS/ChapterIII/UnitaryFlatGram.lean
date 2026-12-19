module

public import ANNS.ChapterIII.UnitaryFlatMetric
public import ANNS.ChapterIII.ChernCurvatureTensor

/-! # ANNS III.2.123. Orthonormality of flat frames and vanishing of the Chern matrix -/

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

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace IsUnitaryFlat
variable {P} (u : P.IsUnitaryFlat)

def adapted (a : P.Display) (i : P.I) : P.Display where
  chart := a.chart
  admitted := a.admitted
  T := P.U i
  frame := P.localFrame i
  base := a.base ⊓ P.U i
  source _ h := a.source h.1
  valid := inf_le_right

theorem orthonormal (i : P.I) (h : x ∈ P.U i) (v w : V x) :
    u.metric.form x v w = OneOne.h 1 (P.read i x v) (P.read i x w) := by
  have he := u.agrees (P.cover x).choose_spec h x x v w
  change _ = OneOne.h 1 ((P.localFrame i).read x v) ((P.localFrame i).read x w) at he
  rwa [P.read_localFrame h,P.read_localFrame h] at he

theorem identity_matrix (a : P.Display) (i : P.I) :
    u.metric.M (adapted a i) = 1 := by
  apply functions_ext
  intro z
  rw [map_one]
  apply Matrix.ext
  intro k l
  rw [u.metric.M_value]
  let y := (adapted a i).e.symm z.val
  have hy : y ∈ P.U i := ((adapted a i).from_domain z.property).2
  change u.metric.form y ((P.localFrame i).write y (Pi.single l 1))
    ((P.localFrame i).write y (Pi.single k 1)) = _
  rw [u.orthonormal i hy,P.write_localFrame hy,P.write_localFrame hy,
    P.read_write hy,P.read_write hy, OneOne.h_matrix,Matrix.one_mulVec]
  simp [dotProduct,Pi.single_apply,Matrix.one_apply,eq_comm]

theorem op_identity (t : Side) {W : Opens (H n)} :
    opMatrix t (1 : Square W r) = 0 := by
  have ht : Typed 0 0 (1 : Square W r) := by
    simpa only [map_one] using includeM_degree (1 : Functions W r r)
  have he := ht.op_mul t (1 : Square W r)
  simp only [one_mul,mul_one] at he
  exact add_left_cancel (he.symm.trans (add_zero _).symm)

theorem gamma_zero (a : P.Display) (i : P.I) : u.metric.Γ (adapted a i) = 0 := by
  rw [Metric.Γ,u.identity_matrix,chern,map_one,op_identity,mul_zero]

theorem theta_frame (a : P.Display) (i : P.I) (h : (adapted a i).base ≤ U) :
    (u.metric.Θ U).val ⟨adapted a i,h⟩ = 0 := by
  rw [u.metric.formula_148]
  dsimp only
  rw [u.gamma_zero]
  exact Matrix.ext fun _ _ ↦ map_zero (onForms _ .anti)

end IsUnitaryFlat

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
