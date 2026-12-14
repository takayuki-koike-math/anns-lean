module

public import ANNS.ChapterI.SingularSubdivisionHomotopy

/-! # Actual singular subdivision and homotopy preserve small chains

Every affine simplex evaluated through a given singular simplex has
image inside that simplex's image. No convexity of a cover set is needed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory
open scoped Simplicial Classical

namespace ANNS.SingularSubdivision

open SimplicialChains SimplicialCochains SmallSingular SubdivisionUniversal
universe u v
variable (X : Type u) [TopologicalSpace X] {κ : Type v} (U : κ → Set X)

theorem evaluation_small {n : ℕ} (s : (singular X) _⦋n⦌)
    (hs : s ∈ (cover X U).obj _) (k : ℕ) (x : VertexTuples.Chains (Vertex.{u} n) k) :
    pushforward (evaluation X s) k x ∈ SubcomplexChains.chains (cover X U) k := by
  obtain ⟨i,hi⟩ := (mem_cover_iff X U _ s).mp hs
  apply chains_mem_of_generators (VertexTuples.simplicial (Vertex.{u} n)) k
    ((SubcomplexChains.chains (cover X U) k).comap (pushforward (evaluation X s) k)) _ x
  intro t
  change pushforward (evaluation X s) k (generator (VertexTuples.simplicial (Vertex.{u} n)) t) ∈
    SubcomplexChains.chains (cover X U) k
  rw [pushforward_generator]
  apply generator_subcomplex
  apply (mem_cover_iff X U _ _).mpr
  refine ⟨i,fun y ↦ ?_⟩
  rw [evaluation_apply]
  exact hi _

theorem subdivision_preserves (n : ℕ) {x : Chains X n}
    (hx : x ∈ SubcomplexChains.chains (cover X U) n) :
    subdivision X n x ∈ SubcomplexChains.chains (cover X U) n := by
  rw [← supported_subcomplex] at hx
  apply map_supported (singular X) n _ (SubcomplexChains.chains (cover X U) n)
    (subdivision X n) _ hx
  intro s hs
  rw [subdivision_generator]
  exact evaluation_small X U s hs n _

theorem correction_preserves (n : ℕ) {x : Chains X n}
    (hx : x ∈ SubcomplexChains.chains (cover X U) n) :
    correction X n x ∈ SubcomplexChains.chains (cover X U) (n+1) := by
  rw [← supported_subcomplex] at hx
  apply map_supported (singular X) n _ (SubcomplexChains.chains (cover X U) (n+1))
    (correction X n) _ hx
  intro s hs
  rw [correction_generator]
  exact evaluation_small X U s hs (n+1) _

end ANNS.SingularSubdivision
