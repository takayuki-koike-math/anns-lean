module

public import ANNS.ChapterIII.BundleMetricPair

/-! # ANNS III.2.20. Compatibility on sections is equivalent to compatibility in all degrees. -/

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

theorem graded_of_rule {B : P.Connection}
    (e : ∀ a : P.Display, MetricRule (h.matrix a) (B.localOp a).matrix)
    (v w : P.MixedForm U) (hv : ∀ a i, v.val a i ∈ totalDegree a.val.domain k)
    (a : P.Inside U) :
    (h.pair v w).exterior.val a = (h.pair (B.D U v) w).val a +
      ((-1:ℂ)^k) • (h.pair v (B.D U w)).val a :=
  (e a.val).pair (h.matrix_type a.val) (B.localOp a.val).one_matrix (hv a) (w.val a)

theorem compatible_iff {B : P.Connection} :
    h.Compatible B ↔ ∀ a : P.Display, MetricRule (h.matrix a) (B.localOp a).matrix := by
  refine ⟨fun e ↦ h.rule_of_compatible e,fun e U v w a ↦ ?_⟩
  have g := h.graded_of_rule (B := B) (k := 0) e (P.asMixed U 0 0 v) (P.asMixed U 0 0 w)
    (fun b i ↦ total_mem (v.property.2 b.val b.property i) rfl) a
  rw [pow_zero,one_smul] at g
  exact g

theorem graded {B : P.Connection} (e : h.Compatible B)
    (v w : P.MixedForm U) (hv : ∀ a i, v.val a i ∈ totalDegree a.val.domain k)
    (a : P.Inside U) :
    (h.pair v w).exterior.val a = (h.pair (B.D U v) w).val a +
      ((-1:ℂ)^k) • (h.pair v (B.D U w)).val a :=
  h.graded_of_rule (h.compatible_iff.mp e) v w hv a

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
