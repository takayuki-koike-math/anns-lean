import ANNS.ChapterII.FaceNeighborhoodCW
import ANNS.ChapterII.FaceNeighborhoodUses

open CategoryTheory TopologicalSpace ANNS ANNS.ChapterII

noncomputable section

open FaceNeighborhood SimplicialStars Topology Set
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open scoped ANNS.CousinData.Flat

variable {X : TopCat.{0}} {ι : Type} (T : Triangulation X ι) {Z : Set X}

include T in
example (h : IsCompact Z) (G : Type) [AddCommGroup G] :
    Along.definition_3_111 Z (GX X G) :=
  constant_leray T h G

example (h : IsSubcomplex T Z) (hc : IsCompact Z) :
    ∃ D : WithRetracts Z,
      (𝓝ˢ Z).HasBasis (fun _ : ℕ ↦ True) (fun n ↦ (D.V n : Set X)) ∧
      (∀ n, IsCompact (closure (D.V n : Set X))) ∧
      ∀ n, closure (D.V (n+1) : Set X) ⊆ (D.V n : Set X) := by
  obtain ⟨D⟩ := with_retracts T hc h
  exact ⟨D,D.basis,D.compact,D.decreasing⟩

variable [CWComplex (univ : Set X)] [T2Space X]
    (C : Cells.Structure X) (Y : Topology.CWComplex.Subcomplex (univ : Set X))

include C in
example (h : IsCompact (Y : Set X)) : Nonempty (WithRetracts (Y : Set X)) :=
  tower_cells C Y h
