module

public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Data.Finset.Lattice.Fold

/-! # A compact open cover has an actual finite supremum equal to top -/

@[expose] public section

namespace ANNS.FiniteOpenCover
open Set TopologicalSpace

theorem exists_finset {X κ : Type*} [TopologicalSpace X] [CompactSpace X]
    (U : κ → Opens X) (hcover : ∀ x,∃ i,x ∈ U i) :
    ∃ s : Finset κ,s.sup U=⊤ := by
  classical
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun i ↦ (U i : Set X))
    (fun i ↦ (U i).isOpen) (fun x _ ↦ mem_iUnion.mpr (hcover x))
  refine ⟨s,top_unique ?_⟩
  intro x _
  obtain ⟨i,hx⟩ := mem_iUnion.mp (hs (mem_univ x))
  obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
  exact (show U i ≤ s.sup U from Finset.le_sup hi) hx

end ANNS.FiniteOpenCover
