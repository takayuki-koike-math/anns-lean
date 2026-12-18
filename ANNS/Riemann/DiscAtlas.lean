module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.RCLike.Real
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Finite covers by coordinate discs

On a compact space charted over ℂ, we can cover by finitely many open coordinate
discs whose closed doubles stay within their charts. Each radius may then be
chosen independently in its full interval without losing the cover. This step
uses only the topology of the charts, so it applies also to disconnected surfaces.
-/

@[expose] public section

noncomputable section

open Set Metric

namespace ANNS.Riemann

/-- A coordinate disc with room to vary its radius. -/
structure DiscChart (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  chart : OpenPartialHomeomorph Y ℂ
  mem_atlas : chart ∈ atlas ℂ Y
  center : ℂ
  radius : ℝ
  radius_pos : 0 < radius
  buffer : closedBall center (2 * radius) ⊆ chart.target

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]

namespace DiscChart

variable (D : DiscChart Y) {s t : ℝ} {x : Y}

/-- The inverse chart image of the open coordinate ball of radius s. -/
def openDisc (s : ℝ) : Set Y := D.chart.symm '' ball D.center s

/-- The inverse chart image of the closed coordinate ball of radius s. -/
def closedDisc (s : ℝ) : Set Y := D.chart.symm '' closedBall D.center s

/-- The inverse chart image of the coordinate circle of radius s. -/
def circle (s : ℝ) : Set Y := D.chart.symm '' sphere D.center s

theorem radius_le_double : D.radius ≤ 2 * D.radius :=
  le_mul_of_one_le_left D.radius_pos.le one_le_two

theorem closedBall_subset_target (hs : s ≤ 2 * D.radius) :
    closedBall D.center s ⊆ D.chart.target :=
  (closedBall_subset_closedBall hs).trans D.buffer

theorem ball_subset_target (hs : s ≤ 2 * D.radius) :
    ball D.center s ⊆ D.chart.target :=
  ball_subset_closedBall.trans (D.closedBall_subset_target hs)

theorem sphere_subset_target (hs : s ≤ 2 * D.radius) :
    sphere D.center s ⊆ D.chart.target :=
  sphere_subset_closedBall.trans (D.closedBall_subset_target hs)

theorem mem_openDisc (hs : s ≤ 2 * D.radius) :
    x ∈ D.openDisc s ↔ x ∈ D.chart.source ∧ dist (D.chart x) D.center < s := by
  rw [openDisc, D.chart.symm_image_eq_source_inter_preimage (D.ball_subset_target hs)]
  rfl

theorem mem_closedDisc (hs : s ≤ 2 * D.radius) :
    x ∈ D.closedDisc s ↔ x ∈ D.chart.source ∧ dist (D.chart x) D.center ≤ s := by
  rw [closedDisc, D.chart.symm_image_eq_source_inter_preimage (D.closedBall_subset_target hs)]
  rfl

theorem mem_circle (hs : s ≤ 2 * D.radius) :
    x ∈ D.circle s ↔ x ∈ D.chart.source ∧ dist (D.chart x) D.center = s := by
  rw [circle, D.chart.symm_image_eq_source_inter_preimage (D.sphere_subset_target hs)]
  rfl

theorem closedDisc_subset_source (hs : s ≤ 2 * D.radius) :
    D.closedDisc s ⊆ D.chart.source :=
  fun _ hx => ((D.mem_closedDisc hs).mp hx).1

theorem openDisc_mono (h : s ≤ t) : D.openDisc s ⊆ D.openDisc t :=
  image_mono (ball_subset_ball h)

theorem openDisc_subset_closedDisc (s : ℝ) : D.openDisc s ⊆ D.closedDisc s :=
  image_mono ball_subset_closedBall

theorem circle_subset_closedDisc (s : ℝ) : D.circle s ⊆ D.closedDisc s :=
  image_mono sphere_subset_closedBall

theorem openDisc_union_circle (s : ℝ) : D.openDisc s ∪ D.circle s = D.closedDisc s := by
  rw [openDisc, circle, closedDisc, ← image_union, ball_union_sphere]

theorem disjoint_openDisc_circle (hs : s ≤ 2 * D.radius) :
    Disjoint (D.openDisc s) (D.circle s) := by
  refine disjoint_left.mpr fun x hx h => ?_
  exact ((D.mem_openDisc hs).mp hx).2.ne ((D.mem_circle hs).mp h).2

theorem closedDisc_sdiff_openDisc (hs : s ≤ 2 * D.radius) :
    D.closedDisc s \ D.openDisc s = D.circle s := by
  ext x
  rw [mem_sdiff, D.mem_closedDisc hs, D.mem_openDisc hs, D.mem_circle hs]
  exact ⟨fun ⟨⟨h, hle⟩, hn⟩ => ⟨h, hle.eq_of_not_lt fun hlt => hn ⟨h, hlt⟩⟩,
    fun ⟨h, he⟩ => ⟨⟨h, he.le⟩, fun hlt => hlt.2.ne he⟩⟩

/-- Parametrize the closed disc by an actual closed ball in the coordinate plane. -/
def closedDiscHomeomorph (hs : s ≤ 2 * D.radius) :
    closedBall D.center s ≃ₜ D.closedDisc s :=
  D.chart.symm.homeomorphOfImageSubsetSource (D.closedBall_subset_target hs) rfl

/-- Parametrize the boundary circle in the same chart. -/
def circleHomeomorph (hs : s ≤ 2 * D.radius) :
    sphere D.center s ≃ₜ D.circle s :=
  D.chart.symm.homeomorphOfImageSubsetSource (D.sphere_subset_target hs) rfl

theorem isOpen_openDisc (hs : s ≤ 2 * D.radius) : IsOpen (D.openDisc s) :=
  D.chart.isOpen_image_symm_of_subset_target isOpen_ball (D.ball_subset_target hs)

theorem isCompact_closedDisc (hs : s ≤ 2 * D.radius) : IsCompact (D.closedDisc s) :=
  (isCompact_closedBall D.center s).image_of_continuousOn
    (D.chart.symm.continuousOn.mono (D.closedBall_subset_target hs))

theorem isCompact_circle (hs : s ≤ 2 * D.radius) : IsCompact (D.circle s) :=
  (isCompact_sphere D.center s).image_of_continuousOn
    (D.chart.symm.continuousOn.mono (D.sphere_subset_target hs))

theorem interior_closedDisc (hs : s ≤ 2 * D.radius) :
    interior (D.closedDisc s) = D.openDisc s := by
  refine Subset.antisymm ?_ (interior_maximal (D.openDisc_subset_closedDisc s)
    (D.isOpen_openDisc hs))
  have hsub := interior_subset.trans (D.closedDisc_subset_source hs)
  have him : D.chart '' interior (D.closedDisc s) ⊆ closedBall D.center s := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((D.mem_closedDisc hs).mp (interior_subset hx)).2
  have hi := interior_maximal him (D.chart.isOpen_image_of_subset_source isOpen_interior hsub)
  rw [interior_closedBall'] at hi
  exact fun x hx => ⟨D.chart x, hi (mem_image_of_mem _ hx), D.chart.left_inv (hsub hx)⟩

variable [T2Space Y]

theorem closure_openDisc (hpos : 0 < s) (hs : s ≤ 2 * D.radius) :
    closure (D.openDisc s) = D.closedDisc s := by
  refine Subset.antisymm (closure_minimal (D.openDisc_subset_closedDisc s)
    (D.isCompact_closedDisc hs).isClosed) ?_
  rw [closedDisc, ← closure_ball D.center hpos.ne']
  apply ContinuousOn.image_closure
  rw [closure_ball D.center hpos.ne']
  exact D.chart.symm.continuousOn.mono (D.closedBall_subset_target hs)

theorem frontier_closedDisc (hs : s ≤ 2 * D.radius) :
    frontier (D.closedDisc s) = D.circle s := by
  rw [frontier, (D.isCompact_closedDisc hs).isClosed.closure_eq,
    D.interior_closedDisc hs, D.closedDisc_sdiff_openDisc hs]

theorem frontier_openDisc (hpos : 0 < s) (hs : s ≤ 2 * D.radius) :
    frontier (D.openDisc s) = D.circle s := by
  rw [frontier, D.closure_openDisc hpos hs, (D.isOpen_openDisc hs).interior_eq,
    D.closedDisc_sdiff_openDisc hs]

end DiscChart

/-- Each point admits a disc centered at that point, including room to double its radius. -/
theorem exists_discChart (x : Y) :
    ∃ D : DiscChart Y, D.chart x = D.center ∧ x ∈ D.openDisc D.radius := by
  let e := chartAt ℂ x
  have hx : x ∈ e.source := mem_chart_source ℂ x
  obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.mp
    (e.open_target.mem_nhds (e.map_source hx))
  have hd : closedBall (e x) (2 * (r / 2)) ⊆ e.target := by
    rw [two_mul, add_halves]
    exact hsub
  let D : DiscChart Y := ⟨e, chart_mem_atlas ℂ x, e x, r / 2, half_pos hr, hd⟩
  exact ⟨D, rfl, e x, mem_ball_self (half_pos hr), e.left_inv hx⟩

/-- A finite family whose smallest open discs already cover the space. -/
structure DiscAtlas (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] where
  size : ℕ
  patch : Fin size → DiscChart Y
  cover : ∀ x : Y, ∃ i, x ∈ (patch i).openDisc (patch i).radius

namespace DiscAtlas

variable (A : DiscAtlas Y)

/-- Permitted choices of radii, including both endpoints. -/
def Admissible (s : Fin A.size → ℝ) : Prop :=
  ∀ i, s i ∈ Icc (A.patch i).radius (2 * (A.patch i).radius)

theorem admissible_radius : A.Admissible (fun i => (A.patch i).radius) :=
  fun i => ⟨le_rfl, (A.patch i).radius_le_double⟩

variable {s : Fin A.size → ℝ}

theorem radius_pos (hs : A.Admissible s) (i : Fin A.size) : 0 < s i :=
  (A.patch i).radius_pos.trans_le (hs i).1

theorem openDisc_cover (hs : A.Admissible s) (x : Y) :
    ∃ i, x ∈ (A.patch i).openDisc (s i) := by
  obtain ⟨i, hi⟩ := A.cover x
  exact ⟨i, (A.patch i).openDisc_mono (hs i).1 hi⟩

theorem closedDisc_cover (hs : A.Admissible s) (x : Y) :
    ∃ i, x ∈ (A.patch i).closedDisc (s i) := by
  obtain ⟨i, hi⟩ := A.openDisc_cover hs x
  exact ⟨i, (A.patch i).openDisc_subset_closedDisc _ hi⟩

end DiscAtlas

/-- Compactness extracts finitely many discs, with no connectedness assumption. -/
theorem exists_discAtlas (Y : Type*) [TopologicalSpace Y] [ChartedSpace ℂ Y] [CompactSpace Y] :
    Nonempty (DiscAtlas Y) := by
  classical
  choose D _ hD using (exists_discChart (Y := Y))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun x : Y => (D x).openDisc (D x).radius)
    (fun x => (D x).isOpen_openDisc (D x).radius_le_double)
    (fun x _ => mem_iUnion.mpr ⟨x, hD x⟩)
  refine ⟨⟨t.card, fun i => D (t.equivFin.symm i).val, ?_⟩⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  exact ⟨t.equivFin ⟨y, hy⟩, by simpa only [Equiv.symm_apply_apply] using hxy⟩

end ANNS.Riemann
