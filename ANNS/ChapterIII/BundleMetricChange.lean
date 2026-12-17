module

public import ANNS.ChapterIII.MetricPositive
public import ANNS.ChapterIII.FieldAdjoint

/-! # ANNS III.2.20. Metric transition formula for the convention of (142). -/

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

namespace Metric

variable {P} (h : P.Metric)

variable (a b : P.Display) (e : a.base ≤ b.base)

include e in
theorem read_change (z : a.domain) (i j : Fin r) :
    evalM z r (atChange (a.substitution b e) (h.M b)) i j =
      h.form (a.e.symm z) (b.basisVector (a.e.symm z) j) (b.basisVector (a.e.symm z) i) := by
  rw [eval_atChange,h.M_value]
  exact congrArg (fun x ↦ h.form x (b.basisVector x j) (b.basisVector x i))
    (b.e.left_inv (b.source (e (a.from_domain z.property))))

include e in
theorem M_change :
    atChange (a.substitution b e) (h.M b) =
      adjS (a.transitionMatrix b e) * h.M a * a.transitionMatrix b e := by
  apply functions_ext
  intro z
  rw [map_mul,map_mul,eval_adjS]
  apply Matrix.ext
  intro i j
  rw [h.read_change a b e,gram_entry,← h.frame_pair,
    a.transition_mul b e z,a.transition_mul b e z,
    a.frame.write_read (a.valid (a.from_domain z.property)),
    a.frame.write_read (a.valid (a.from_domain z.property))]
  rfl

include e in
theorem matrix_change :
    pullM (a.substitution b e) r (h.matrix b) =
      adj (a.transitionForm b e) * h.matrix a * a.transitionForm b e := by
  rw [matrix,pull_include,h.M_change a b e,map_mul,map_mul,adjS_forms]
  rfl

def Γ (a : P.Display) : Square a.domain r := chern (h.M a)

theorem gamma_type (a : P.Display) : Typed 1 0 (h.Γ a) := chern_type _

include e in
theorem gauge :
    Gauge (a.substitution b e) (a.transitionForm b e) (h.Γ a) (h.Γ b) :=
  chern_gauge _ (h.unit a) (h.unit b) (a.transition_unit b e)
    (a.transition_hol b e) (h.matrix_change a b e)

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
