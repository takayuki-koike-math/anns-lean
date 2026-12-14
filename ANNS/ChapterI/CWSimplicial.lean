module

public import ANNS.ChapterI.TriangulatedGoodCover
public import Mathlib.Topology.CWComplex.Classical.Basic

/-! # ANNS I.7.20 — simplicial charts on an actual locally finite CW complex
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter Topology.RelCWComplex
open scoped Classical
universe u v w

namespace ANNS.SimplicialStars.Cells

variable {X : Type u} [TopologicalSpace X] [CWComplex (univ : Set X)]

abbrev Index (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  Σ n,cell (univ : Set X) n

abbrev Nodes (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] :=
  cell (univ : Set X) 0

def disk (i : Index X) : Set X := closedCell i.1 i.2
def interiorCell (i : Index X) : Set X := openCell i.1 i.2
def zeroCell (v : Nodes X) : Set X := closedCell 0 v

theorem exists_disk (x : X) : ∃ i : Index X, x ∈ disk i := by
  have h : x ∈ ⋃ n, ⋃ j : cell (univ : Set X) n, closedCell n j := by
    rw [CWComplex.union]
    exact mem_univ _
  obtain ⟨n,hn⟩ := mem_iUnion.mp h
  obtain ⟨j,hj⟩ := mem_iUnion.mp hn
  exact ⟨⟨n,j⟩,hj⟩

/-- Local data of the simplicial structure on pp.89–90. A cell's standard
simplex uses its own vertices as coordinate labels, extended by zero.
No homeomorphism on the whole complex or good cover is part of the data. -/
structure Structure (X : Type u) [TopologicalSpace X] [CWComplex (univ : Set X)] where
  finite_near : LocallyFinite (interiorCell (X := X))
  nodes : Index X → Finset (Nodes X)
  nodes_iff (i : Index X) (v : Nodes X) : v ∈ nodes i ↔ zeroCell v ⊆ disk i
  size (i : Index X) : (nodes i).card = i.1 + 1
  chart (i : Index X) : ↥(disk i) ≃ₜ ↥(closedFace (nodes i))
  facet (i : Index X) (v : Nodes X) : v ∈ nodes i → 1 < (nodes i).card →
    ∃ j, nodes j = (nodes i).erase v
  common (i j : Index X) : (disk i ∩ disk j).Nonempty →
    ∃ k, disk k = disk i ∩ disk j ∧
      ∀ (x : X) (hk : x ∈ disk k) (hi : x ∈ disk i) (hj : x ∈ disk j),
        (chart i ⟨x,hi⟩).val = (chart k ⟨x,hk⟩).val ∧
        (chart j ⟨x,hj⟩).val = (chart k ⟨x,hk⟩).val

variable (T : Structure X)

include T in
theorem disk_finite [T2Space X] : LocallyFinite (disk (X := X)) := by
  have e : disk (X := X) = fun i ↦ closure (interiorCell i) := by
    funext i
    exact closure_openCell_eq_closedCell.symm
  rw [e]
  exact T.finite_near.closure

end ANNS.SimplicialStars.Cells
