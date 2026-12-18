module

public import ANNS.Riemann.DiscAtlas
public import Mathlib.Topology.GDelta.Basic
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Splitting a finite coordinate-disc cover into closed pieces

The first disc containing a point away from the circles determines its open
piece. The closures of these pieces cover the surface and have disjoint interiors.
Each closure lies in a single chart. No regularity of the circle intersections is
needed here, and some pieces may be empty or disconnected.
-/

@[expose] public section

noncomputable section

open Set

namespace ANNS.Riemann.DiscAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (A : DiscAtlas Y)

/-- Remove all earlier closed discs from the current open disc. -/
def piece (s : Fin A.size → ℝ) (i : Fin A.size) : Set Y :=
  (A.patch i).openDisc (s i) \ ⋃ j < i, (A.patch j).closedDisc (s j)

/-- The closed part assigned to a chart, possibly empty or disconnected. -/
def panel (s : Fin A.size → ℝ) (i : Fin A.size) : Set Y := closure (A.piece s i)

/-- The union of all the coordinate circles. -/
def boundaries (s : Fin A.size → ℝ) : Set Y := ⋃ i, (A.patch i).circle (s i)

variable {s : Fin A.size → ℝ} {i j : Fin A.size} {x : Y}

theorem mem_piece :
    x ∈ A.piece s i ↔ x ∈ (A.patch i).openDisc (s i) ∧
      ∀ j < i, x ∉ (A.patch j).closedDisc (s j) := by
  simp only [piece, mem_sdiff, mem_iUnion, not_exists]

theorem piece_subset_panel (s : Fin A.size → ℝ) (i : Fin A.size) :
    A.piece s i ⊆ A.panel s i := subset_closure

theorem isClosed_panel (s : Fin A.size → ℝ) (i : Fin A.size) : IsClosed (A.panel s i) :=
  isClosed_closure

theorem disjoint_piece_closedDisc_of_lt (s : Fin A.size → ℝ) (h : j < i) :
    Disjoint (A.piece s i) ((A.patch j).closedDisc (s j)) :=
  disjoint_left.mpr fun _ hx => (A.mem_piece.mp hx).2 j h

theorem disjoint_piece (s : Fin A.size → ℝ) (h : i ≠ j) :
    Disjoint (A.piece s i) (A.piece s j) := by
  have aux {k l : Fin A.size} (hkl : k < l) : Disjoint (A.piece s l) (A.piece s k) :=
    (A.disjoint_piece_closedDisc_of_lt s hkl).mono_right fun _ hx =>
      (A.patch k).openDisc_subset_closedDisc _ (A.mem_piece.mp hx).1
  exact h.lt_or_gt.elim (fun h' => (aux h').symm) aux

theorem isCompact_boundaries (hs : A.Admissible s) : IsCompact (A.boundaries s) :=
  isCompact_iUnion fun i => (A.patch i).isCompact_circle (hs i).2

theorem circle_subset_boundaries (s : Fin A.size → ℝ) (i : Fin A.size) :
    (A.patch i).circle (s i) ⊆ A.boundaries s :=
  fun _ hx => mem_iUnion.mpr ⟨i, hx⟩

theorem disjoint_panel_openDisc_of_lt (hs : A.Admissible s) (h : j < i) :
    Disjoint (A.panel s i) ((A.patch j).openDisc (s j)) :=
  ((A.disjoint_piece_closedDisc_of_lt s h).mono_right
    ((A.patch j).openDisc_subset_closedDisc _)).closure_left
      ((A.patch j).isOpen_openDisc (hs j).2)

variable [T2Space Y]

theorem isOpen_piece (hs : A.Admissible s) (i : Fin A.size) : IsOpen (A.piece s i) :=
  ((A.patch i).isOpen_openDisc (hs i).2).sdiff
    ((Set.toFinite (Iio i)).isClosed_biUnion fun j _ =>
      ((A.patch j).isCompact_closedDisc (hs j).2).isClosed)

theorem panel_subset_closedDisc (hs : A.Admissible s) (i : Fin A.size) :
    A.panel s i ⊆ (A.patch i).closedDisc (s i) :=
  closure_minimal (fun _ hx => (A.patch i).openDisc_subset_closedDisc _ (A.mem_piece.mp hx).1)
    ((A.patch i).isCompact_closedDisc (hs i).2).isClosed

theorem panel_subset_source (hs : A.Admissible s) (i : Fin A.size) :
    A.panel s i ⊆ (A.patch i).chart.source :=
  (A.panel_subset_closedDisc hs i).trans ((A.patch i).closedDisc_subset_source (hs i).2)

theorem isCompact_panel (hs : A.Admissible s) (i : Fin A.size) : IsCompact (A.panel s i) :=
  ((A.patch i).isCompact_closedDisc (hs i).2).of_isClosed_subset
    (A.isClosed_panel s i) (A.panel_subset_closedDisc hs i)

/-- Taking the closure of the piece and then its interior recovers the piece. -/
theorem interior_panel (hs : A.Admissible s) (i : Fin A.size) :
    interior (A.panel s i) = A.piece s i := by
  refine Subset.antisymm ?_ (A.isOpen_piece hs i).subset_interior_closure
  have hi := interior_mono (A.panel_subset_closedDisc hs i)
  rw [(A.patch i).interior_closedDisc (hs i).2] at hi
  intro x hx
  refine A.mem_piece.mpr ⟨hi hx, fun j hj => ?_⟩
  have hd := ((A.disjoint_panel_openDisc_of_lt hs hj).mono_left
    interior_subset).closure_right isOpen_interior
  rw [(A.patch j).closure_openDisc (A.radius_pos hs j) (hs j).2] at hd
  exact disjoint_left.mp hd hx

theorem frontier_panel (hs : A.Admissible s) (i : Fin A.size) :
    frontier (A.panel s i) = A.panel s i \ A.piece s i := by
  rw [frontier, (A.isClosed_panel s i).closure_eq, A.interior_panel hs i]

theorem frontier_panel_eq_frontier_piece (hs : A.Admissible s) (i : Fin A.size) :
    frontier (A.panel s i) = frontier (A.piece s i) := by
  rw [A.frontier_panel hs i, (A.isOpen_piece hs i).frontier_eq]
  rfl

/-- An overlap is supported on the circle of the earlier disc. -/
theorem inter_panel_subset_circle_of_lt (hs : A.Admissible s) (h : i < j) :
    A.panel s i ∩ A.panel s j ⊆ (A.patch i).circle (s i) := by
  rw [← (A.patch i).closedDisc_sdiff_openDisc (hs i).2]
  exact fun _ hx => ⟨A.panel_subset_closedDisc hs i hx.1,
    disjoint_left.mp (A.disjoint_panel_openDisc_of_lt hs h) hx.2⟩

theorem inter_panel_subset_boundaries (hs : A.Admissible s) (h : i ≠ j) :
    A.panel s i ∩ A.panel s j ⊆ A.boundaries s := by
  rcases h.lt_or_gt with hij | hji
  · exact (A.inter_panel_subset_circle_of_lt hs hij).trans (A.circle_subset_boundaries s i)
  · rw [inter_comm]
    exact (A.inter_panel_subset_circle_of_lt hs hji).trans (A.circle_subset_boundaries s j)

/-- Later circles are unnecessary when describing the frontier of a panel. -/
theorem frontier_panel_subset_circles (hs : A.Admissible s) (i : Fin A.size) :
    frontier (A.panel s i) ⊆ ⋃ j ≤ i, (A.patch j).circle (s j) := by
  rw [A.frontier_panel hs i]
  rintro x ⟨hx, hn⟩
  by_cases ho : x ∈ (A.patch i).openDisc (s i)
  · have he : ∃ j < i, x ∈ (A.patch j).closedDisc (s j) := by
      by_contra! h
      exact hn (A.mem_piece.mpr ⟨ho, h⟩)
    obtain ⟨j, hj, hcl⟩ := he
    refine mem_iUnion₂.mpr ⟨j, hj.le, ?_⟩
    rw [← (A.patch j).closedDisc_sdiff_openDisc (hs j).2]
    exact ⟨hcl, disjoint_left.mp (A.disjoint_panel_openDisc_of_lt hs hj) hx⟩
  · refine mem_iUnion₂.mpr ⟨i, le_rfl, ?_⟩
    rw [← (A.patch i).closedDisc_sdiff_openDisc (hs i).2]
    exact ⟨A.panel_subset_closedDisc hs i hx, ho⟩

theorem frontier_panel_subset_boundaries (hs : A.Admissible s) (i : Fin A.size) :
    frontier (A.panel s i) ⊆ A.boundaries s := by
  intro x hx
  obtain ⟨j, _, hj⟩ := mem_iUnion₂.mp (A.frontier_panel_subset_circles hs i hx)
  exact mem_iUnion.mpr ⟨j, hj⟩

theorem isNowhereDense_boundaries (hs : A.Admissible s) : IsNowhereDense (A.boundaries s) := by
  apply IsNowhereDense.iUnion
  intro i
  rw [← (A.patch i).frontier_closedDisc (hs i).2, isClosed_frontier.isNowhereDense_iff]
  exact interior_frontier ((A.patch i).isCompact_closedDisc (hs i).2).isClosed

theorem interior_boundaries (hs : A.Admissible s) : interior (A.boundaries s) = ∅ :=
  (A.isCompact_boundaries hs).isClosed.isNowhereDense_iff.mp (A.isNowhereDense_boundaries hs)

omit [T2Space Y] in
/-- Off the circles, the first closed disc containing a point assigns it to a piece. -/
theorem exists_mem_piece (hs : A.Admissible s) (hx : x ∉ A.boundaries s) :
    ∃ i, x ∈ A.piece s i := by
  let S := {i : Fin A.size | x ∈ (A.patch i).closedDisc (s i)}
  obtain ⟨i, hi, hmin⟩ :=
    Set.exists_min_image S id (Set.toFinite S) (A.closedDisc_cover hs x)
  refine ⟨i, A.mem_piece.mpr ⟨?_, fun j hj h => hj.not_ge (hmin j h)⟩⟩
  by_contra hn
  apply hx
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [← (A.patch i).closedDisc_sdiff_openDisc (hs i).2]
  exact ⟨hi, hn⟩

theorem dense_iUnion_piece (hs : A.Admissible s) : Dense (⋃ i, A.piece s i) :=
  (interior_eq_empty_iff_dense_compl.mp (A.interior_boundaries hs)).mono fun _ hx =>
    mem_iUnion.mpr (A.exists_mem_piece hs hx)

theorem iUnion_panel (hs : A.Admissible s) : (⋃ i, A.panel s i) = univ := by
  simpa only [closure_iUnion_of_finite, panel] using (A.dense_iUnion_piece hs).closure_eq

theorem panel_cover (hs : A.Admissible s) (x : Y) : ∃ i, x ∈ A.panel s i :=
  mem_iUnion.mp ((A.iUnion_panel hs).symm ▸ mem_univ x)

end ANNS.Riemann.DiscAtlas
