import ANNS.Riemann.Triangulation

/-! # Finite triangulations and finite good covers

Two uses of the compact Riemann surface theorem with the existing Chapter I API.
The index type of the cover consists of vertices which occur in the complex.
-/

open ANNS.SimplicialStars Set
open scoped Manifold ContDiff

namespace RiemannExamples

universe u
variable (Y : Type u) [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) ∞ Y] [T2Space Y] [CompactSpace Y]

theorem finite_triangulation :
    ∃ (ι : Type u) (T : Triangulation Y ι), Finite T.Vertex ∧ Finite T.complex.faces := by
  obtain ⟨ι, ⟨T⟩⟩ := ANNS.Riemann.compact_riemann_triangulable Y
  exact ⟨ι, T, T.finite_vertices, T.finite_faces⟩

theorem finite_good_cover :
    ∃ (ι : Type u) (U : ι → Set Y), Finite ι ∧ (∀ i, IsOpen (U i)) ∧
      (⋃ i, U i) = univ ∧ ∀ s : Finset ι, s.Nonempty →
        (⋂ i ∈ s, U i).Nonempty → ContractibleSpace ↥(⋂ i ∈ s, U i) := by
  obtain ⟨_, T, hV, _⟩ := finite_triangulation Y
  exact ⟨T.Vertex, T.openStar, hV, T.isOpen_openStar, T.iUnion_openStar,
    T.intersection_contractible⟩

#print axioms finite_triangulation
#print axioms finite_good_cover

end RiemannExamples
