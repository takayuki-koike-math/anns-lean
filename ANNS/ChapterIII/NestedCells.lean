module

public import ANNS.ChapterIII.RestrictTriangulation
public import ANNS.ChapterIII.AdaptedCells

/-! # ANNS III.2.55. Nested subcomplexes and restriction to the given subset -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Filter Topology
namespace ANNS.ChapterIII.Triangulations

open SimplicialStars SimplicialStars.Cells Topology.RelCWComplex
open scoped Classical

variable {X : Type} [TopologicalSpace X]

open ChapterII.FaceNeighborhood

variable [CWComplex (univ : Set X)] [T2Space X] {A B : Set X}
    (T : Structure X) (ha : IsClosed A) (hc : Adapted A)

def induced : Triangulation A (Nodes X) :=
  restricted T.triangulation (cellFaces_subset T (selected ha hc))
    (cellFaces_mem T (selected ha hc))

theorem induced_faces (hb : IsClosed B) (hd : Adapted B) (h : B ⊆ A) :
    (cellFaces T (selected hb hd)).faces ⊆ (induced T ha hc).complex.faces := by
  rintro s ⟨hn,i,hi,hs⟩
  change interiorCell i ⊆ B at hi
  exact ⟨hn,i,hi.trans h,hs⟩

theorem inside (hb : IsClosed B) (hd : Adapted B) (h : B ⊆ A) :
    IsSubcomplex (induced T ha hc) ((Subtype.val : A → X) ⁻¹' B) :=
  ⟨_,induced_faces T ha hc hb hd h,fun x ↦ cellFaces_mem T (selected hb hd) x.val⟩

def nested (hb : IsClosed B) (hd : Adapted B) (h : B ⊆ A) :
    CWComplex.Subcomplex (selected ha hc : Set X) where
  carrier := B
  I n := {i | openCell (C := (selected ha hc : Set X)) n i ⊆ B}
  closed' := hb
  union' := by
    rw [empty_union]
    apply Subset.antisymm (iUnion₂_subset fun n i ↦ i.property)
    intro x hx
    have hx' : x ∈ (selected hb hd : Set X) := hx
    rw [← CWComplex.Subcomplex.union] at hx'
    obtain ⟨n,i,hi⟩ := mem_iUnion₂.mp hx'
    have hs : openCell n i.val ⊆ B := i.property
    exact mem_iUnion₂.mpr ⟨n,⟨⟨i.val,hs.trans h⟩,hs⟩,hi⟩

theorem nested_carrier (hb : IsClosed B) (hd : Adapted B) (h : B ⊆ A) :
    (nested ha hc hb hd h : Set X) = B := rfl

end ANNS.ChapterIII.Triangulations
