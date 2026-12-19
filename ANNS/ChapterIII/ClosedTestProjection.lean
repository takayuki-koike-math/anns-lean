module

public import ANNS.ChapterIII.LineL2Maximal
public import ANNS.ChapterIII.EnergyCauchySequence

/-! # ANNS III.2.113. Projection of transported tests to the kernel with exact control of the adjoint -/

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

variable {h k} (e : Lighter h k) (v : Tests P p (q+1))

structure Projects (w : L2Forms g k p (q+1)) : Prop where
  closed : w ∈ (dolbeault g k p (q+1)).ker
  pair : ∀ u,u ∈ (dolbeault g k p (q+1)).ker →
    ⟪w,u⟫_ℂ = ⟪embed g h p (q+1) v,lowerL2 g e p (q+1) u⟫_ℂ

theorem exists_projects : ∃ w,Projects g e v w := by
  let T := dolbeault g k p (q+1)
  let : CompleteSpace T.ker := (Operator.isClosed_ker T (dolbeault_closed g k _ _)).completeSpace_coe
  obtain ⟨w,hw,z,hz,he⟩ := T.ker.exists_add_mem_mem_orthogonal
    (embed g k p (q+1) (ratioTest h k v))
  refine ⟨w,hw,fun u hu ↦ ?_⟩
  rw [← lowerL2_pair g e,he,inner_add_left,(T.ker.mem_orthogonal' z).mp hz u hu,add_zero]

variable {e v} {w : L2Forms g k p (q+1)}

theorem Projects.adjoint (hw : Projects g e v w) :
    (w,embed g k p q (ratioTest h k (testB g h p q v))) ∈ (dolbeault g k p q).adjoint.graph := by
  let T := dolbeault g k p q
  have ht (x : T.domain) :
      ⟪embed g k p q (ratioTest h k (testB g h p q v)),x.val⟫_ℂ = ⟪w,T x⟫_ℂ := by
    have hm : (x.val,T x) ∈ T.graph := T.mem_graph_iff.mpr ⟨x,rfl,rfl⟩
    rw [hw.pair (T x) (dolbeault_complex g k p q ⟨x,rfl⟩),lowerL2_pair g e]
    exact ((weak_iff g h _ _).mp ((lowerL2_graph g e _ _).mpr hm) v).symm
  have hm := LinearPMap.mem_adjoint_domain_of_exists (T := T) w ⟨_,ht⟩
  exact T.adjoint.mem_graph_iff.mpr ⟨⟨w,hm⟩,rfl,
    LinearPMap.adjoint_apply_eq (dolbeault_dense g k p q) _ ht⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
