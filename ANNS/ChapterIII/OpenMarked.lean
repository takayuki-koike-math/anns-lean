module

public import ANNS.ChapterIII.SimplicialOpen
public import ANNS.ChapterIII.CurveTriangulations

/-! # Subordination, marking and discrete subsets in arbitrary dimension -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Set Function Topology ANNS.SimplicialStars
open scoped Classical
namespace ANNS.ChapterIII.Triangulations

variable {ι : Type} {X : Type} [TopologicalSpace X] {K : PreAbstractSimplicialComplex ι}


open CWBridge ComplexGeometry.AnalyticGeometry TopologicalSpace

theorem fine_of_triangulable [T2Space X] (h : Triangulable X) : Fine X := by
  obtain ⟨_,⟨T⟩⟩ := h
  intro V hv
  obtain ⟨κ,U,_,hu⟩ := subordinate_open T (V := univ) (G := range V)
    (subset_univ _) (fun x _ => ⟨V x,mem_range_self _,hv x⟩)
  let e := (Homeomorph.Set.univ X).symm
  refine ⟨κ,along e U,?_⟩
  intro s
  obtain ⟨_,⟨x,rfl⟩,hs⟩ := hu _ s.property
  exact ⟨x,fun y hy => hs (e y) hy⟩

theorem marked_of_triangulable [T2Space X] [LocallyCompactSpace X]
    [SecondCountableTopology X] (h : Triangulable X) : Marked X :=
  (fine_of_triangulable h).descend (f := id) (C := ∅)
    (Homeomorph.refl X).isProperMap surjective_id
    (fun _ _ => finite_empty.subset inter_subset_left) (fun _ _ he hn => (hn he).elim)

end ANNS.ChapterIII.Triangulations

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
open ANNS.ChapterII.Ringed Triangulations

variable {R : LocRingSpC} {A : Set R.space} {m : ℕ}

/-- Arbitrary analytic subsets of a discrete analytic set in any
triangulable complex space can be handled in the ambient space. -/
theorem theorem_2_55_discrete (h : IsComplexSpace R) (ht : Triangulable R.space)
    (ha : AnalyticSubset R A) (hd : IsDiscrete A)
    {B : Fin m → Set (vanishing R A).base}
    (hb : ∀ j, AnalyticSubset (vanishing R A).object (B j)) :
    Triangulates A (fun j => (vanishing R A).j '' B j) := by
  let := h.hausdorff
  let := h.countable
  let := remark_2_30 h
  have hs := sparse_of_closed_discrete (analytic_closed ha) hd
  have he (j : Fin m) : (vanishing R A).j '' B j ⊆ A := by
    rintro _ ⟨y,_,rfl⟩
    exact (support_vanishing ha).le y.property
  have hz (j : Fin m) := analytic_closed
    (IdealComparison.image_analytic _ (B j) (finite_vanishing h ha) (hb j))
  exact triangulates_of_sparse_frontier (marked_of_triangulable ht)
    (analytic_closed ha) (hs.mono (analytic_closed ha).frontier_subset) hz
    (fun j => hs.mono ((hz j).frontier_subset.trans (he j))) he

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry
