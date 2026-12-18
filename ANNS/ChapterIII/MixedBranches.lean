module

public import ANNS.ChapterIII.MixedBranchGerms
public import ANNS.ChapterIII.TwoBranchesClosed

/-! # ANNS III.2.49. Intrinsic components at the dimension jump -/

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

namespace Mixed

open Atlas

def atVertex (E : Set (H 3)) : SetGerm M.object vertex :=
  setGerm M.object vertex (M.j ⁻¹' E)

theorem cover : germ plane ⊔ germ axis = germ M.support := by
  rw [germ,germ,← set_union,support]
  rfl

theorem two : Two (atVertex plane) (atVertex axis) :=
  Two.of_trace M vertex plane axis (example_2_31_i ambient.manifold) modelSpace.1
    plane_irreducible axis_irreducible plane_not_le axis_not_le cover

theorem components_vertex : components modelSpace.1 (analytic_top modelSpace.1 vertex) =
    {atVertex plane,atVertex axis} := two.exact_pair modelSpace.1

theorem dim_plane : ofGerm M.object vertex (atVertex plane) = 2 := by
  refine (trace_dimension M vertex plane (le_sup_left.trans_eq cover)).trans ?_
  simpa using! plane_at.dimension

theorem dim_axis : ofGerm M.object vertex (atVertex axis) = 1 := by
  refine (trace_dimension M vertex axis (le_sup_right.trans_eq cover)).trans ?_
  simpa using! axis_at.dimension

theorem max_eq : localDim M.object vertex = max (2 : Value) 1 := by
  rw [two.dimension modelSpace.1,dim_plane,dim_axis]

theorem line_limit :
    Tendsto (fun z : ℂ ↦ (onLine z : M.object.space)) (𝓝[≠] 0) (𝓝 vertex) ∧
      (∀ᶠ z : ℂ in 𝓝[≠] 0, localDim M.object (onLine z) = 1) ∧
      localDim M.object vertex = 2 := by
  refine ⟨?_,?_,vertex_dim⟩
  · simpa only [line_zero] using! (line_continuous.continuousWithinAt (x := 0) (s := {0}ᶜ)).tendsto
  exact (show ∀ᶠ z : ℂ in 𝓝[≠] 0, z ≠ 0 from self_mem_nhdsWithin).mono fun _ hz ↦ line_dim hz

end Mixed

end Dimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
