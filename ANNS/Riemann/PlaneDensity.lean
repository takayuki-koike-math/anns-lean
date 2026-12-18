module

public import ANNS.Riemann.Drawing

/-!
# Avoiding finitely many graphs and vertical cuts

Each vertical slice of a drawing is finite, including all isolated points.
This allows us to perturb the two coordinates in succession inside any open
rectangle. A closed cover of the resulting points covers the full closure.
-/

@[expose] public section

open Set

namespace ANNS.Riemann.Drawing

variable {S : Set (ℝ × ℝ)} (d : Drawing S)
include d

theorem finite_vertical_slice (x : ℝ) : {y : ℝ | (x, y) ∈ S}.Finite := by
  have h : (⋃ L ∈ d.arcs, {y : ℝ | (x, y) ∈ L}).Finite := by
    refine d.finite.biUnion fun L hL => ?_
    obtain ⟨a, b, f, _, _, rfl⟩ := d.graph L hL
    exact (finite_singleton (f x)).subset fun _ hy => hy.2
  apply (h.union (d.finite_points.image Prod.snd)).subset
  intro y hy
  change (x, y) ∈ S at hy
  rw [← d.cover] at hy
  rcases hy with ⟨L, hL, hxy⟩ | hxy
  · exact Or.inl (mem_iUnion₂.mpr ⟨L, hL, hxy⟩)
  · exact Or.inr ⟨(x, y), hxy, rfl⟩

theorem finite_inter_verticals (M : Set ℝ) (hM : M.Finite) :
    (S ∩ {p | p.1 ∈ M}).Finite := by
  have h : (⋃ x ∈ M, Prod.mk x '' {y : ℝ | (x, y) ∈ S}).Finite :=
    hM.biUnion fun x _ => (d.finite_vertical_slice x).image _
  apply h.subset
  rintro ⟨x, y⟩ ⟨hxy, hx⟩
  exact mem_iUnion₂.mpr ⟨x, hx, y, hxy, rfl⟩

theorem closure_avoiding {U : Set (ℝ × ℝ)} (ho : IsOpen U) (M : Set ℝ) (hM : M.Finite) :
    closure {p ∈ U | p.1 ∉ M ∧ p ∉ S} = closure U := by
  refine Subset.antisymm (closure_mono fun _ hp => hp.1) (closure_minimal ?_ isClosed_closure)
  rintro ⟨x, y⟩ hxy
  refine mem_closure_iff.mpr fun V hV hv => ?_
  obtain ⟨I, J, hi, hj, hx, hy, hsub⟩ :=
    isOpen_prod_iff.mp (hV.inter ho) x y ⟨hv, hxy⟩
  obtain ⟨u, hu, hum⟩ := (infinite_of_mem_nhds x (hi.mem_nhds hx)).exists_notMem_finite hM
  obtain ⟨v, hv', hvs⟩ := (infinite_of_mem_nhds y (hj.mem_nhds hy)).exists_notMem_finite
    (d.finite_vertical_slice u)
  have huv : (u, v) ∈ V ∩ U := hsub ⟨hu, hv'⟩
  exact ⟨(u, v), huv.1, huv.2, hum, hvs⟩

/-- A closed set covering all points off the drawing and the cuts suffices. -/
theorem closure_subset_of_cover {U T : Set (ℝ × ℝ)} (ho : IsOpen U)
    (M : Set ℝ) (hM : M.Finite) (ht : IsClosed T)
    (h : ∀ p ∈ U, p.1 ∉ M → p ∉ S → p ∈ T) : closure U ⊆ T := by
  rw [← d.closure_avoiding ho M hM]
  exact closure_minimal (fun p hp => h p hp.1 hp.2.1 hp.2.2) ht

end ANNS.Riemann.Drawing
