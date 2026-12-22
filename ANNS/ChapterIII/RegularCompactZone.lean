module

public import ANNS.ChapterIII.RegularChartDimension

/-! # ANNS III.2.96. Compact ambient charts with uniform projection data. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2270000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.RegularIntegration

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open ANNS.ChapterIII ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules
open ComplexGeometry.AnalyticGeometry
open LocalCoordinates
open ComplexGeometry.AnalyticGeometry.Integration
open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat
variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k p q : ℕ}
    {A B : Set R.space} {D : Opens (H n)}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Bidegree Bidegree.Frame Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable {ι : Type} (t : ι → s.domain.space) {u : ι → s.domain.space → ℝ}

/-- A compact Euclidean set in an ambient chart, contained in a region of
uniformly bounded projections. -/
structure Zone (a : h.chart.atlas.Pure n) (A : Set R.space) (p : ℕ) where
  center : R.space
  tile : Set (H n)
  compact : IsCompact tile
  inside : tile ⊆ (a.coord center).target
  region : Set (H n)
  small : tile ⊆ region
  control : Control (chartSet h a A center ∩ region) p

namespace Zone

variable {h a}
variable (Z : Zone h a A p)

/-- The compact ambient region specified by the Euclidean set B. -/
def patch (B : Set (H n)) := (a.coord Z.center).symm '' B

theorem patch_compact {B : Set (H n)} (hb : IsCompact B) (hs : B ⊆ Z.tile) :
    IsCompact (Z.patch B) := hb.image_of_continuousOn
  ((a.coord Z.center).continuousOn_symm.mono (hs.trans Z.inside))

theorem patch_closed {B : Set (H n)} (hb : IsCompact B) (hs : B ⊆ Z.tile) :
    IsClosed (Z.patch B) := by
  let := h.hausdorff
  exact (Z.patch_compact hb hs).isClosed

theorem patch_inside {B : Set (H n)} (hs : B ⊆ Z.tile) :
    Z.patch B ⊆ (a.coord Z.center).source :=
  image_subset_iff.mpr fun _ hx => (a.coord Z.center).map_target (Z.inside (hs hx))

theorem coord_mem {B : Set (H n)} (hs : B ⊆ Z.tile) {y : R.space}
    (hy : y ∈ Z.patch B) : a.coord Z.center y ∈ B := by
  obtain ⟨z,hz,rfl⟩ := hy
  rwa [(a.coord Z.center).right_inv (Z.inside (hs hz))]

theorem maps (ha : AnalyticSubset R A) {B : Set (H n)} (hs : B ⊆ Z.tile) :
    MapsTo (s.inChart h a Z.center) (s.project ⁻¹' Z.patch B)
      ((chartSet h a A Z.center ∩ Z.region) ∩ B) := by
  intro y hy
  have hz := Z.coord_mem hs (show s.project y ∈ Z.patch B from hy)
  exact ⟨⟨chartSet_mem h a (Z.patch_inside hs hy) (s.mem_set ha y),
    Z.small (hs hz)⟩,hz⟩

theorem subset_window {B : Set (H n)} (hs : B ⊆ Z.tile) :
    s.project ⁻¹' Z.patch B ⊆ s.window h a Z.center :=
  preimage_mono (Z.patch_inside hs)

end Zone

theorem zone_at (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
    (hx : x ∈ A) :
    ∃ Z : Zone h a A p, ∃ c r, 0 < r ∧ Z.tile = closedBall c r ∧
      Z.patch Z.tile ∈ 𝓝 x := by
  obtain ⟨U,hu,⟨Hc⟩⟩ := chart_control h a ha hp (a.mem x) hx
  let e := a.coord x
  have hq := e.open_target.mem_nhds (e.map_source (a.mem x))
  obtain ⟨r,hr,ht⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hq hu)
  let Z : Zone h a A p := ⟨x,closedBall (e x) r,isCompact_closedBall _ _,
    ht.trans inter_subset_left,U,ht.trans inter_subset_right,Hc⟩
  refine ⟨Z,e x,r,hr,rfl,?_⟩
  have hv : e ⁻¹' closedBall (e x) r ∈ 𝓝 x :=
    (e.continuousAt (a.mem x)) (closedBall_mem_nhds _ hr)
  exact mem_of_superset (inter_mem (e.open_source.mem_nhds (a.mem x)) hv)
    fun y hy => ⟨e y,hy.2,e.left_inv hy.1⟩

end ANNS.ChapterIII.RegularIntegration
