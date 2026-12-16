module

public import ANNS.ChapterII.FaceNeighborhoodSubcomplex
public import ANNS.ChapterI.CWHomeomorph
public import Mathlib.Topology.CWComplex.Classical.Subcomplex

/-! # ANNS II.3.117. Read subcomplexes directly from the cells of a simplicial CW structure. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.FaceNeighborhood

open SimplicialStars SimplicialStars.Cells Set Topology Filter Topology.RelCWComplex
open scoped Classical
universe u
variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]
    (T : Structure X) [T2Space X] (Z : Topology.CWComplex.Subcomplex (univ : Set X))


/-- Use all nonempty faces of the cells selected by the CW subcomplex. -/
def cellFaces : PreAbstractSimplicialComplex (Nodes X) where
  faces := {s | s.Nonempty ∧ ∃ i : Index X, i.2 ∈ Z.I i.1 ∧ s ⊆ T.nodes i}
  isRelLowerSet_faces := by
    rintro s ⟨hs,i,hi,ht⟩
    exact ⟨hs,fun _ h hn ↦ ⟨hn,i,hi,Finset.Subset.trans h ht⟩⟩

omit [T2Space X] in
theorem cellFaces_subset : (cellFaces T Z).faces ⊆ T.complex.faces := by
  rintro s ⟨hs,i,_,ht⟩
  exact T.subset_cell s hs i ht

theorem cellFaces_mem (x : X) :
    x ∈ Z ↔ (T.realize x).val ∈ realization (cellFaces T Z) := by
  constructor
  · intro hx
    have h : x ∈ (Z : Set X) := hx
    rw [← Topology.CWComplex.Subcomplex.union_closedCell Z] at h
    obtain ⟨n,hn⟩ := mem_iUnion.mp h
    obtain ⟨j,hj⟩ := mem_iUnion.mp hn
    let i : Index X := ⟨n,j.val⟩
    exact ⟨T.nodes i,⟨T.nonempty i,i,j.property,Finset.Subset.refl _⟩,T.on_face (i := i) hj⟩
  · rintro ⟨s,⟨_,i,hi,ht⟩,hs⟩
    have h : T.realize x ∈ T.piece i := closedFace_mono ht hs
    rw [← T.realize_image] at h
    obtain ⟨y,hy,e⟩ := h
    have he : y = x := T.realize_bijective.1 e
    exact he ▸ Z.closedCell_subset_of_mem hi hy

theorem of_cells : IsSubcomplex T.triangulation (Z : Set X) :=
  ⟨cellFaces T Z,cellFaces_subset T Z,cellFaces_mem T Z⟩

include T in
theorem cells_basis :
    (𝓝ˢ (Z : Set X)).HasBasis (fun V : Opens X ↦ Nonempty (StrongRetraction (Z : Set X) V))
      (fun V ↦ (V : Set X)) :=
  subcomplex_basis T.triangulation (of_cells T Z)

end ANNS.ChapterII.FaceNeighborhood
