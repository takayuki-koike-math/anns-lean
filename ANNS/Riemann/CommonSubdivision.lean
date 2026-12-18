module

public import ANNS.Riemann.DiscTiling
public import ANNS.Riemann.CircleEdges
public import ANNS.Riemann.EdgePartners

/-! # A common set of marked points for all closed disc faces -/

public section
open Set
namespace ANNS.Riemann

variable {X : Type*} [TopologicalSpace X] [T2Space X] {U : Set (Set X)}

/-- Mark the triple points and two or more points on each boundary.
The resulting closed edges agree as subsets of the surface, without any
requirement that the original chart coordinates agree along them. -/
theorem DiscTiling.common_subdivision (h : DiscTiling U) :
    ∃ (M : Set X) (B : Set X → Set (Set X)), M.Finite ∧
      (∀ V ∈ U, BoundaryPartition V M (B V)) ∧
      ∀ L ∈ (⋃ V ∈ U, B V), ∀ J ∈ (⋃ V ∈ U, B V), L ≠ J → L ∩ J ⊆ M := by
  classical
  obtain ⟨T,hT,ht⟩ := h.finite_marks
  choose seed hseed hpart using (fun V : U =>
    (h.disc _ V.property).exists_boundary_partition)
  let M := T ∪ ⋃ V : U, seed V
  let _ : Finite U := finite_coe_iff.mpr h.finite
  have hm : M.Finite := hT.union (finite_iUnion hseed)
  have hall (V : Set X) : ∃ B, V ∈ U → BoundaryPartition V M B := by
    by_cases hv : V ∈ U
    · obtain ⟨B,hB⟩ := hpart ⟨V,hv⟩ M hm
        ((subset_iUnion seed ⟨V,hv⟩).trans subset_union_right)
      exact ⟨B,fun _ => hB⟩
    · exact ⟨∅,fun he => (hv he).elim⟩
  choose B hb using hall
  refine ⟨M,B,hm,hb,h.toRegularOpenCover.edge_meet ?_ B hb⟩
  intro V hV W hW Z hZ hVW hVZ hWZ
  exact (ht V hV W hW Z hZ hVW hVZ hWZ).trans subset_union_left

end ANNS.Riemann
