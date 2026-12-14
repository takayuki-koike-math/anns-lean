module

public import ANNS.ChapterI.TriangulatedGoodCover
public import ANNS.ChapterI.SmallSingularOpenCover

/-! # Actual triangulated open-star Cech cohomology is ordinary singular cohomology

The good-cover property is proved from the given actual triangulation.
No all-singular comparison or subdivision datum is supplied. The Cech
complex retains arbitrary ordered tuples, repetitions, and permutations.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open CategoryTheory Set
open scoped Classical

namespace ANNS.SimplicialStars.Triangulation

universe u v w
variable {X : Type u} [TopologicalSpace X] {ι : Type v} (T : Triangulation X ι)

theorem tuple_intersection_contractible (q : ℕ) (t : Fin (q+1) → T.Vertex)
    (h : (⋂ i,T.openStar (t i)).Nonempty) : ContractibleSpace (⋂ i,T.openStar (t i)) := by
  let s : Finset T.Vertex := Finset.univ.image t
  have he : (⋂ i,T.openStar (t i))=(⋂ v ∈ s,T.openStar v) := by
    ext x
    simp [s]
  rw [he] at h ⊢
  exact T.intersection_contractible s (Finset.univ_nonempty.image t) h

theorem openStar_cover (x : X) : ∃ v,x ∈ T.openStar v := by
  apply mem_iUnion.mp
  rw [T.iUnion_openStar]
  trivial

def ordinaryCechEquiv (F : Type w) [AddCommGroup F] [Module ℂ F] (n : ℕ) :
    AlgebraicTopology.SingularCohomology X F n ≃ₗ[ℂ]
      CechComplexCoefficients.Cohomology T.openStar F n :=
  SmallSingular.goodOpenCoverOrdinaryCechEquiv X T.openStar T.isOpen_openStar T.openStar_cover
    F T.tuple_intersection_contractible n

end ANNS.SimplicialStars.Triangulation
