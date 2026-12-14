module

public import ANNS.ChapterI.BoundaryDomainFrontier

/-! # Closedness and geometric frontier of a boundary-adapted region

The chart conditions force the region to be closed. The actual frontier is
covered by exactly the boundary charts and their coordinate hyperplanes.
-/

@[expose] public section
open Set

namespace ANNS
open BoxFormStokes

theorem DomainChartKind.isClosed_region {n : ℕ} (s : DomainChartKind n) : IsClosed s.region := by
  cases s with
  | outside => exact isClosed_empty
  | inside => exact isClosed_univ
  | boundary i => exact isClosed_le continuous_const (continuous_apply i)

namespace BoundaryDomainCharts
variable {n : ℕ} {M A : Type*} [TopologicalSpace M]
    {c : A → OpenPartialHomeomorph M (Model n)} {Ω : Set M}
    (R : BoundaryDomainCharts c Ω)

theorem frontier_iff {j : A} {x : M} (hx : x ∈ (c j).source) :
    x ∈ frontier Ω ↔ ∃ i : Fin (n+1),R.kind j=.boundary i ∧ c j x i=0 := by
  rw [← (R.isImage j).frontier.apply_mem_iff hx]
  cases hj : R.kind j with
  | outside => simp [DomainChartKind.region]
  | inside => simp [DomainChartKind.region]
  | boundary i => simp [DomainChartKind.region,frontier_halfSpace]

include R in
theorem isClosed (hc : ∀ x,∃ j,x ∈ (c j).source) : IsClosed Ω := by
  apply isClosed_of_closure_subset
  intro x hx
  obtain ⟨j,hj⟩ := hc x
  have hy := ((R.isImage j).closure.apply_mem_iff hj).mpr hx
  rw [(R.kind j).isClosed_region.closure_eq] at hy
  exact (R.isImage j).apply_mem_iff hj |>.mp hy

theorem frontier_covered (hc : ∀ x,∃ j,x ∈ (c j).source) {x : M} (hx : x ∈ frontier Ω) :
    ∃ (j : A) (i : Fin (n+1)),x ∈ (c j).source ∧ R.kind j=.boundary i ∧ c j x i=0 := by
  obtain ⟨j,hj⟩ := hc x
  obtain ⟨i,hi,hxi⟩ := (R.frontier_iff hj).mp hx
  exact ⟨j,i,hj,hi,hxi⟩

end BoundaryDomainCharts
end ANNS
