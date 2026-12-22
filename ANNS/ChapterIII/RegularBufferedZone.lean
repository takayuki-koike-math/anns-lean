module

public import ANNS.ChapterIII.RegularCompactZone
public import ANNS.ChapterIII.RegularSmallBalls
public import ANNS.ChapterIII.RegularSingularMeasure

/-! # ANNS III.2.96. A compact neighborhood with room to enlarge all balls. -/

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
open scoped ENNReal NNReal
open MeasureTheory MeasureTheory.Measure Metric
variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n) (q : R.space)
    {S : LocRingSpC} (f : T ⟶ R)
variable {h a} (Z : Zone h a A p) {c : H n} {r : ℝ}

namespace Zone

theorem patch_open {D : Set (H n)} (hd : IsOpen D) (hs : D ⊆ Z.tile) :
    IsOpen (Z.patch D) :=
  (a.coord Z.center).symm.isOpen_image_of_subset_source hd (hs.trans Z.inside)

theorem patch_mem {D : Set (H n)} (hs : D ⊆ Z.tile) {x : R.space} :
    x ∈ Z.patch D ↔ x ∈ (a.coord Z.center).source ∧ a.coord Z.center x ∈ D :=
  ⟨fun hx => ⟨Z.patch_inside hs hx,Z.coord_mem hs hx⟩,
    fun hx => ⟨_,hx.2,(a.coord Z.center).left_inv hx.1⟩⟩

/-- A buffered compact neighborhood inside a single projection region. -/
structure Buffered (K : Set R.space) where
  compact : IsCompact K
  inside : K ⊆ Z.patch Z.tile
  margin : ℝ
  pos : 0 < margin
  thick : ∀ y ∈ (a.coord Z.center) '' K, closedBall y margin ⊆ Z.tile

end Zone

theorem buffered_at (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p) (hx : x ∈ A) :
    ∃ (Z : Zone h a A p) (K : Set R.space), K ∈ 𝓝 x ∧ Nonempty (Z.Buffered K) := by
  obtain ⟨U,hu,⟨Hc⟩⟩ := chart_control h a ha hp (a.mem x) hx
  let e := a.coord x
  have hq := e.open_target.mem_nhds (e.map_source (a.mem x))
  obtain ⟨r,hr,ht⟩ := nhds_basis_closedBall.mem_iff.mp (inter_mem hq hu)
  let Z : Zone h a A p := ⟨x,closedBall (e x) r,isCompact_closedBall _ _,
    ht.trans inter_subset_left,U,ht.trans inter_subset_right,Hc⟩
  let B := closedBall (e x) (r/2)
  have hb : B ⊆ Z.tile := closedBall_subset_closedBall (half_le_self hr.le)
  refine ⟨Z,Z.patch B,?_,⟨Z.patch_compact (isCompact_closedBall _ _) hb,
    image_mono hb,r/2,half_pos hr,?_⟩⟩
  · have hv : e ⁻¹' B ∈ 𝓝 x := (e.continuousAt (a.mem x)) (closedBall_mem_nhds _ (half_pos hr))
    exact mem_of_superset (inter_mem (e.open_source.mem_nhds (a.mem x)) hv)
      fun y hy => ⟨e y,hy.2,e.left_inv hy.1⟩
  · rintro _ ⟨y,hy,rfl⟩ z hz
    exact mem_closedBall.mpr ((dist_triangle z (a.coord Z.center y) (e x)).trans
      ((add_le_add (mem_closedBall.mp hz) (mem_closedBall.mp (Z.coord_mem hb hy))).trans_eq
        (add_halves r)))

end ANNS.ChapterIII.RegularIntegration
