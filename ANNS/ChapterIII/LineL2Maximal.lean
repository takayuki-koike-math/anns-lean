module

public import ANNS.ChapterIII.MetricRatioTest
public import ANNS.ChapterIII.LineL2Contraction

/-! # ANNS III.2.113. Compatibility with the maximal Dolbeault graph and its adjoint -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
open L2Existence
open scoped LinearPMap

variable {h k} (e : Lighter h k)

theorem lowerL2_pair (v : Tests P p q) (u : L2Forms g k p q) :
    ⟪embed g k p q (ratioTest h k v),u⟫_ℂ =
      ⟪embed g h p q v,lowerL2 g e p q u⟫_ℂ := by
  refine (embed_dense g k p q).induction ?_ ?_ u
  · rintro _ ⟨w,rfl⟩
    rw [lowerL2_apply,ratio_test_pair]
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner (lowerL2 g e p q).continuous)

theorem lowerL2_graph (u : L2Forms g k p q) (v : L2Forms g k p (q+1)) :
    (lowerL2 g e p q u,lowerL2 g e p (q+1) v) ∈ (dolbeault g h p q).graph ↔
      (u,v) ∈ (dolbeault g k p q).graph := by
  rw [weak_iff,weak_iff]
  constructor
  · intro h₁ a
    rw [← ratio_test_back g k h a,ratio_testB,lowerL2_pair g e,lowerL2_pair g e]
    exact h₁ _
  · intro h₁ a
    rw [← lowerL2_pair g e,← lowerL2_pair g e,← ratio_testB]
    exact h₁ _

theorem lowerL2_closed (u : L2Forms g k p q) :
    lowerL2 g e p q u ∈ (dolbeault g h p q).ker ↔ u ∈ (dolbeault g k p q).ker := by
  rw [← graph_zero,← graph_zero]
  simpa only [map_zero] using lowerL2_graph g e u 0

theorem lowerL2_adjoint (v : Tests P p q) :
    (lowerL2 g e p q).adjoint (embed g h p q v) = embed g k p q (ratioTest h k v) := by
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,lowerL2_pair g e]

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
