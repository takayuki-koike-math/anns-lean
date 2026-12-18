module

public import ANNS.ChapterII.FaceNeighborhoodCells
public import Mathlib.Topology.CWComplex.Classical.Finite

/-! # ANNS III.2.55. From compatible open cells to genuine CW subcomplexes -/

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

variable [CWComplex (univ : Set X)] {A B : Set X}

def Adapted (A : Set X) : Prop :=
  ∀ i : Cells.Index X, interiorCell i ⊆ A ∨ Disjoint (interiorCell i) A

def selected (ha : IsClosed A) (hc : Adapted A) :
    CWComplex.Subcomplex (univ : Set X) where
  carrier := A
  I n := {i | openCell (C := (univ : Set X)) n i ⊆ A}
  closed' := ha
  union' := by
    rw [empty_union]
    apply Subset.antisymm (iUnion₂_subset fun n i ↦ i.property)
    intro x hx
    have h : x ∈ ⋃ (n : ℕ) (i : cell (univ : Set X) n), openCell n i := by
      rw [CWComplex.iUnion_openCell_eq_complex]
      exact mem_univ _
    obtain ⟨n,hi⟩ := mem_iUnion.mp h
    obtain ⟨i,hx'⟩ := mem_iUnion.mp hi
    have hsub := (hc ⟨n,i⟩).resolve_right fun hd ↦ disjoint_left.mp hd hx' hx
    exact mem_iUnion₂.mpr ⟨n,⟨i,hsub⟩,hx'⟩

theorem selected_set (ha : IsClosed A) (hc : Adapted A) :
    (selected ha hc : Set X) = A := rfl

variable [T2Space X] (T : Structure X)
open ChapterII.FaceNeighborhood

theorem as_faces (ha : IsClosed A) (hc : Adapted A) :
    IsSubcomplex T.triangulation A :=
  of_cells T (selected ha hc)

theorem all_faces (ha : IsClosed A) (hc : Adapted A)
    {i : Cells.Index X} (hx : (interiorCell i ∩ A).Nonempty) : disk i ⊆ A := by
  apply (selected ha hc).closedCell_subset_of_mem (n := i.1) (i := i.2)
  exact (hc i).resolve_right hx.not_disjoint

include T in
theorem finite_selected (ha : IsClosed A) (hc : Adapted A) (hk : IsCompact A) :
    CWComplex.Finite (selected ha hc : Set X) := by
  apply RelCWComplex.finite_iff_finite_cells.mpr
  let I := {i : Cells.Index X | (interiorCell i ∩ A).Nonempty}
  have hI : I.Finite := T.finite_near.finite_nonempty_inter_compact hk
  let : Finite I := hI.to_subtype
  let f : (Σ n, (selected ha hc).I n) → I := fun ⟨n,i⟩ ↦
    ⟨⟨n,i.val⟩, (openCell_nonempty n i.val).mono (subset_inter (Subset.refl _) i.property)⟩
  apply Finite.of_injective f
  rintro ⟨n,i⟩ ⟨m,j⟩ e
  have he : (⟨n,i.val⟩ : Cells.Index X) = ⟨m,j.val⟩ := congrArg Subtype.val e
  obtain ⟨rfl,hij⟩ := Sigma.mk.inj he
  exact congrArg (Sigma.mk n) (Subtype.ext (eq_of_heq hij))

end ANNS.ChapterIII.Triangulations
