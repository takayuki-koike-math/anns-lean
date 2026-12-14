module

public import ANNS.ChapterI.SingularSubdivisionIteration
public import ANNS.ChapterI.SingularSubdivisionSupport
public import ANNS.ChapterI.SubdivisionAffineMesh
public import ANNS.ChapterI.SubcomplexSubdivision

/-! # Actual singular subdivision eventually makes every chain small

No subdivision datum, excision theorem, or comparison is assumed.
The construction combines actual evaluated affine subdivision, its mesh
estimate, compactness of the simplex, and the Lebesgue number lemma.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Filter Topology
open scoped Simplicial Topology Classical

namespace ANNS.SingularSubdivision

open SimplicialChains SimplicialCochains SmallSingular SubdivisionUniversal SubdivisionGeometry
universe u v
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)
    (hU : ∀ i,IsOpen (U i)) (hcover : ∀ x,∃ i,x ∈ U i)

include hU hcover in
theorem eventually_small_generator (n : ℕ) (s : (singular X) _⦋n⦌) :
    ∃ N,((subdivision X n)^N) (generator (singular X) s) ∈
      SubcomplexChains.chains (cover X U) n := by
  obtain ⟨ε,hε,H⟩ := evaluation_mesh_small X U hU hcover s
  have ht : Tendsto (fun N : ℕ ↦ (ratio n)^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nonneg n) (ratio_lt_one n)
  obtain ⟨N,hN⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  refine ⟨N,?_⟩
  rw [subdivision_pow_generator]
  have hm : ((VertexTuples.subdivision (Vertex.{u} n) (center n) n)^N) (universal n) ∈
      meshSupport (coordinates n) n ((ratio n)^N) := by
    simpa only [mul_one] using subdivision_pow_mesh (coordinates n) (center n)
      (center_coordinates n) n N 1 (universal_mesh n)
  apply map_supported (VertexTuples.simplicial (Vertex.{u} n)) n _
    (SubcomplexChains.chains (cover X U) n) (pushforward (evaluation X s) n) _ hm
  intro t ht
  rw [pushforward_generator]
  exact generator_subcomplex (singular X) n (cover X U) (H n ((ratio n)^N) hN t ht)

include hU hcover in
theorem eventually_small (n : ℕ) (x : Chains X n) :
    ∃ N,((subdivision X n)^N) x ∈ SubcomplexChains.chains (cover X U) n :=
  eventually_small_of_generators (singular X) n (SubcomplexChains.chains (cover X U) n)
    (subdivision X n) (fun _ hx ↦ subdivision_preserves X U n hx)
    (eventually_small_generator X U hU hcover n) x

def data : SubcomplexSubdivision.Data (cover X U) where
  subdivision := subdivisionMap X
  homotopy := subdivisionHomotopy X
  preserves n x hx := subdivision_preserves X U n hx
  homotopy_preserves n x hx := by
    rw [ChainComplex.prev ℕ n,subdivisionHomotopy_component]
    exact correction_preserves X U n hx
  eventually_small n x := eventually_small X U hU hcover n x

end ANNS.SingularSubdivision
