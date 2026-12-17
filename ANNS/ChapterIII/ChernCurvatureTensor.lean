module

public import ANNS.ChapterIII.ChernHolomorphicDifferential

/-! # ANNS III.2.20. The Chern curvature and its (1,1) type as a global End(E)-valued form. -/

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

theorem partial_square (v : P.Form U p q) :
    h.partialH U (p+1) q (h.partialH U p q v) = 0 :=
  Subtype.ext (funext fun a ↦ holOp_square (h.unit a.val) (v.val a))

def Θ (U : Opens X) := h.connection.tensor U

theorem restrict_curvature (e : T ≤ U) : (h.Θ U).restrict e = h.Θ T :=
  h.connection.tensor_restrict e

theorem theta_change (a b : P.Display) (ha : a.base ≤ U) (hb : b.base ≤ U)
    (e : a.base ≤ b.base) :
    pullM (a.substitution b e) r ((h.Θ U).val ⟨b,hb⟩) =
      a.inverseTransition b e * (h.Θ U).val ⟨a,ha⟩ * a.transitionForm b e :=
  h.connection.change_curvature a b e

theorem formula_148 (a : P.Inside U) :
    (h.Θ U).val a = opMatrix .anti (h.Γ a.val) := by
  change curvature (h.connection.localOp a.val).matrix = _
  rw [h.matrix_eq]
  exact Bidegree.WithFrame.Connection.formula_148 (h.unit a.val)

theorem theta_type (a : P.Inside U) : Typed 1 1 ((h.Θ U).val a) := by
  rw [h.formula_148]
  exact (h.gamma_type a.val).op_anti

theorem square (v : P.MixedForm U) : h.connection.D U (h.connection.D U v) = (h.Θ U).wedge v :=
  DFunLike.congr_fun (h.connection.square U) v

theorem mixed (v : P.Form U p q) :
    (h.Θ U).wedge (P.asMixed U p q v) = P.asMixed U (p+1) (q+1)
      (h.partialH U p (q+1) (P.dbar U p q v) + P.dbar U (p+1) q (h.partialH U p q v)) := by
  rw [← h.square,h.decomposition,map_add,h.decomposition,h.decomposition,
    h.partial_square,P.dbar_square,map_zero,map_zero,zero_add,add_zero,add_comm,map_add]

theorem skew (a : P.Inside U) :
    adj ((h.Θ U).val a) * h.matrix a.val + h.matrix a.val * (h.Θ U).val a = 0 :=
  metric_curvature (h.rule_of_compatible h.compatible a.val) (h.matrix_type a.val)
    (h.connection.localOp a.val).one_matrix

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
