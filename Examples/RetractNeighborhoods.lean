import ANNS.ChapterII.FaceNeighborhoodLines

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open SimplicialStars FaceNeighborhood Transition.FlatClass.Extension Topology
open scoped ANNS.CousinData.Flat

variable {X : TopCat.{0}} {ι : Type} {Z : Set X} (T : Triangulation X ι) (h : IsSubcomplex T Z)

include T h in
example : (𝓝ˢ Z).HasBasis (fun V : Opens X ↦ Nonempty (StrongRetraction Z V))
    (fun V ↦ (V : Set X)) :=
  subcomplex_basis T h

include T h in
example {W : Set X} (hw : W ∈ 𝓝ˢ Z) :
    ∃ N : Opens X, (N : Set X) ⊆ W ∧ UniqueOn Z N Circle ℂ ∧
      ∀ G : Subgroup ℂˣ, UniqueOn Z N G ℂ := by
  obtain ⟨N,k,_,a,_,c⟩ := example_3_117_cofinal T h hw
  exact ⟨N,k,a,c⟩
