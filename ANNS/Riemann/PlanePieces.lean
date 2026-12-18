module

public import ANNS.Riemann.DiscPieces
public import ANNS.Riemann.SlicingDirection

/-!
# Coordinate images of pieces and their vertical slices

Shearing the coordinate plane preserves the topology of each panel. Its
frontier is covered by the images of the portions of the coordinate circles
inside the chart's closed disc.
-/

@[expose] public section

noncomputable section

open Set

namespace ANNS.Riemann

namespace DiscAtlas

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] (A : DiscAtlas Y)

/-- The open piece in the sheared coordinate plane. -/
def planePiece (s : Fin A.size → ℝ) (i : Fin A.size) (k : ℝ) : Set (ℝ × ℝ) :=
  (shear k ∘ (A.patch i).chart) '' A.piece s i

/-- The entire closed panel in the sheared coordinate plane. -/
def planePanel (s : Fin A.size → ℝ) (i : Fin A.size) (k : ℝ) : Set (ℝ × ℝ) :=
  (shear k ∘ (A.patch i).chart) '' A.panel s i

variable [T2Space Y] {s : Fin A.size → ℝ}

/-- Coordinates restricted to a panel give a homeomorphism onto its planar image. -/
def panelHomeomorph (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    A.panel s i ≃ₜ A.planePanel s i k :=
  ((A.patch i).chart.transHomeomorph (shear k)).homeomorphOfImageSubsetSource
    (A.panel_subset_source hs i) rfl

@[simp]
theorem panelHomeomorph_apply (hs : A.Admissible s) (i : Fin A.size) (k : ℝ)
    (x : A.panel s i) :
    (A.panelHomeomorph hs i k x).val = shear k ((A.patch i).chart x) := rfl

@[simp]
theorem panelHomeomorph_symm_apply (hs : A.Admissible s) (i : Fin A.size) (k : ℝ)
    (z : A.planePanel s i k) :
    ((A.panelHomeomorph hs i k).symm z).val = (A.patch i).chart.symm ((shear k).symm z) := rfl

theorem isOpen_planePiece (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    IsOpen (A.planePiece s i k) :=
  ((A.patch i).chart.transHomeomorph (shear k)).isOpen_image_of_subset_source
    (A.isOpen_piece hs i) ((A.piece_subset_panel s i).trans (A.panel_subset_source hs i))

theorem isCompact_planePanel (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    IsCompact (A.planePanel s i k) :=
  (A.isCompact_panel hs i).image_of_continuousOn
    ((shear k).continuous.comp_continuousOn
      ((A.patch i).chart.continuousOn.mono (A.panel_subset_source hs i)))

theorem closure_planePiece (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    closure (A.planePiece s i k) = A.planePanel s i k := by
  refine Subset.antisymm (closure_minimal (image_mono (A.piece_subset_panel s i))
    (A.isCompact_planePanel hs i k).isClosed) ?_
  exact ContinuousOn.image_closure ((shear k).continuous.comp_continuousOn
    ((A.patch i).chart.continuousOn.mono (A.panel_subset_source hs i)))

/-- The entire frontier, including points shared with earlier discs, remains
in the domain on which the coordinates are injective. -/
theorem frontier_planePiece (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    frontier (A.planePiece s i k) =
      (shear k ∘ (A.patch i).chart) '' frontier (A.panel s i) := by
  rw [(A.isOpen_planePiece hs i k).frontier_eq, A.closure_planePiece hs i k,
    A.frontier_panel hs i]
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hn⟩
    exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hn⟩, rfl⟩
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro ⟨y, hy, he⟩
    have h : y = x := (A.patch i).chart.injOn
      (A.panel_subset_source hs i (A.piece_subset_panel s i hy))
      (A.panel_subset_source hs i hx) ((shear k).injective he)
    exact hn (h ▸ hy)

theorem frontier_planePiece_subset (hs : A.Admissible s) (i : Fin A.size) (k : ℝ) :
    frontier (A.planePiece s i k) ⊆
      (shear k ∘ (A.patch i).chart) '' (A.boundaries s ∩ (A.patch i).closedDisc (s i)) := by
  rw [A.frontier_planePiece hs i k]
  apply image_mono
  refine subset_inter (A.frontier_panel_subset_boundaries hs i) ?_
  rw [A.frontier_panel hs i]
  exact fun _ hx => A.panel_subset_closedDisc hs i hx.1

end DiscAtlas

/-- The vertical line through an interior point of a relatively compact open
set meets its frontier both below and above the point. The two extreme heights
of the compact vertical slice suffice, even if the slice is disconnected. -/
theorem exists_vertical_frontier {U : Set (ℝ × ℝ)} (ho : IsOpen U)
    (hc : IsCompact (closure U)) {x y : ℝ} (hxy : (x, y) ∈ U) :
    ∃ a b : ℝ, a < y ∧ y < b ∧ (x, a) ∈ frontier U ∧ (x, b) ∈ frontier U := by
  let V := {t : ℝ | (x, t) ∈ closure U}
  have hline : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hv : IsCompact V := (hc.image continuous_snd).of_isClosed_subset
    (isClosed_closure.preimage hline) (fun t ht => ⟨(x, t), ht, rfl⟩)
  have hy : y ∈ V := subset_closure hxy
  obtain ⟨a, ha, hmin⟩ := hv.exists_isLeast ⟨y, hy⟩
  obtain ⟨b, hb, hmax⟩ := hv.exists_isGreatest ⟨y, hy⟩
  have hna : (x, a) ∉ U := by
    intro h
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((ho.preimage hline).mem_nhds h)
    obtain ⟨t, ht, hta⟩ := exists_between hl
    have htV : t ∈ V := subset_closure (hsub ⟨ht, hta.trans hu⟩)
    exact hta.not_ge (hmin htV)
  have hnb : (x, b) ∉ U := by
    intro h
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ :=
      mem_nhds_iff_exists_Ioo_subset.mp ((ho.preimage hline).mem_nhds h)
    obtain ⟨t, hbt, ht⟩ := exists_between hu
    have htV : t ∈ V := subset_closure (hsub ⟨hl.trans hbt, ht⟩)
    exact hbt.not_ge (hmax htV)
  rw [ho.frontier_eq]
  exact ⟨a, b, (hmin hy).lt_of_ne (fun e => hna (e.symm ▸ hxy)),
    (hmax hy).lt_of_ne (fun e => hnb (e ▸ hxy)), ⟨ha, hna⟩, ⟨hb, hnb⟩⟩

end ANNS.Riemann
