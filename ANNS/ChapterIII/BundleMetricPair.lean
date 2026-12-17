module

public import ANNS.ChapterIII.BundleMetricChange
public import ANNS.ChapterIII.PairMetricTest

/-! # ANNS III.2.20. Frame independence and the compatibility condition on sections. -/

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

variable {U : Opens X}

def pair (v w : P.MixedForm U) : P.BaseForm U where
  val a := pairing (h.matrix a.val) (v.val a) (w.val a)
  change a b ha hb e := by
    rw [P.mixed_change v a b ha hb e,P.mixed_change w a b ha hb e,
      a.transition_eq b e,a.transition_eq b e,pairing_pull]
    exact pairing_change (a.transition_degree b e) (h.matrix_change a b e) _ _

theorem pair_formula (v w : P.MixedForm U) (a : P.Inside U) :
    (h.pair v w).val a = ∑ j, ∑ i,
      scalar a.val.domain (h.gram a.val j i) * v.val a j * cbar a.val.domain (w.val a i) :=
  pair_expansion _ _ _

/-- Compatibility written for actual smooth sections on every open set.
Both sides are compared in every display of the scalar form. -/
def Compatible (B : P.Connection) : Prop :=
  ∀ (U : Opens X) (v w : P.Form U 0 0) (a : P.Inside U),
    let s := P.asMixed U 0 0 v
    let t := P.asMixed U 0 0 w
    (h.pair s t).exterior.val a =
      (h.pair (B.connection U v).val t).val a + (h.pair s (B.connection U w).val).val a

theorem rule_of_compatible {B : P.Connection} (e : h.Compatible B) (a : P.Display) :
    MetricRule (h.matrix a) (B.localOp a).matrix := by
  refine (sections_test (h.matrix_type a) (B.localOp a).one_matrix).mpr fun u v ↦ ?_
  have E := e a.base (a.localSection u) (a.localSection v) ⟨a,le_rfl⟩
  change d (direction a.domain)
      (pairing _ ((a.localSection u).val ⟨a,le_rfl⟩) ((a.localSection v).val ⟨a,le_rfl⟩)) =
    pairing _ ((B.connection a.base (a.localSection u)).val.val ⟨a,le_rfl⟩)
      ((a.localSection v).val ⟨a,le_rfl⟩) +
    pairing _ ((a.localSection u).val ⟨a,le_rfl⟩)
      ((B.connection a.base (a.localSection v)).val.val ⟨a,le_rfl⟩) at E
  rw [a.localSection_apply,a.localSection_apply,B.localSection_op,B.localSection_op,
    Operator.local_formula,Operator.local_formula] at E
  exact E

end Metric

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
