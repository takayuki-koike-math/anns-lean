module

public import ANNS.ChapterIII.CrossingDimension
public import ANNS.ChapterIII.ThickLineNilpotent
public import ANNS.ChapterIII.MixedBranches

/-! # ANNS III.2.49. The double line, the crossing and components of unequal dimension -/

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

open LocalCoordinates

namespace Dimension

open Branches
open scoped ENat

theorem double_line :
    IsComplexSpace (ThickLine.power 1).object ∧
    Pure (ThickLine.power 1).object 1 ∧
    Nonempty (Reduction.object (ThickLine.power 1).object ≅ (Node.B 1).object) ∧
    IsComplexManifold (Reduction.object (ThickLine.power 1).object) ∧
    ∀ p : (ThickLine.power 1).base,
      ThickLine.w 1 p ≠ 0 ∧ ThickLine.w 1 p ^ 2 = 0 ∧
      SingularAt (ThickLine.power 1).object p :=
  ⟨ThickLine.modelSpace 1,ThickLine.pure 1,⟨ThickLine.reduction 1⟩,ThickLine.reduced_manifold 1,
    fun p ↦ ⟨ThickLine.w_ne 0 p,ThickLine.w_pow 1 p,ThickLine.singular 0 p⟩⟩

open Mixed

theorem example_2_49 :
    Pure (Atlas.DoublePoint.power 0).object 0 ∧ Pure (Atlas.DoublePoint.power 1).object 0 ∧
    Pure (ThickLine.power 1).object 1 ∧
    (∀ p, SingularAt (ThickLine.power 1).object p) ∧
    Pure Node.J.object 1 ∧ SingularAt Node.J.object Node.origin ∧
    (∀ i, ofGerm Node.J.object Node.origin (NodeBranches.line i) = 1) ∧
    Reduced M.object ∧ ConnectedSpace M.object.space ∧ dim M.object = 2 ∧
    (∀ n, ¬ Pure M.object n) ∧
    (∀ z, z ≠ 0 → localDim M.object (onLine z) = 1) ∧
    localDim M.object vertex = max (2 : Value) 1 ∧
    components modelSpace.1 (analytic_top modelSpace.1 vertex) =
      {atVertex plane,atVertex axis} ∧
    ofGerm M.object vertex (atVertex plane) = 2 ∧ ofGerm M.object vertex (atVertex axis) = 1 :=
  ⟨thick_pure 0,thick_pure 1,double_line.2.1,ThickLine.singular 0,node_pure,Node.singular,
    NodeBranches.dimension_line,modelSpace.2,connected,global_dim,not_pure,
    fun _ ↦ line_dim,max_eq,components_vertex,dim_plane,dim_axis⟩

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
