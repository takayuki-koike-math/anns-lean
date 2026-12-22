module

public import ANNS.ChapterIII.RegularBallMask

/-! # ANNS III.2.96. Smooth global scalar with prescribed values near the singular locus. -/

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
open scoped ComplexOrder BoundedContinuousFunction
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (atPoint HasType PureCurrent PositiveCurrent Weak Strong supportedOn compactSupport
    SmoothScalar mulTest MeasureCoefficients Closed)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
variable {h a} {Z : Zone h a A p} [Fintype ι] (B : Z.Balls ι)

namespace Zone.Balls

def cutoff (y : R.space) : ℂ :=
  if y ∈ (a.coord Z.center).source then B.mask (a.coord Z.center y) else 0

theorem cutoff_eq {y : R.space} (hy : y ∈ (a.coord Z.center).source) :
    B.cutoff y = B.mask (a.coord Z.center y) := ite_eq_left hy

theorem cutoff_coord {z : H n} (hz : z ∈ (a.coord Z.center).target) :
    B.cutoff ((a.coord Z.center).symm z) = B.mask z := by
  rw [B.cutoff_eq ((a.coord Z.center).map_target hz),(a.coord Z.center).right_inv hz]

theorem cutoff_zero {y : R.space} (hy : y ∉ Z.patch Z.tile) : B.cutoff y = 0 := by
  by_cases hh : y ∈ (a.coord Z.center).source
  · rw [B.cutoff_eq hh]
    exact B.mask_zero fun hz => hy ((Z.patch_mem Subset.rfl).mpr ⟨hh,hz⟩)
  exact ite_eq_right hh

theorem cutoff_off {y : R.space} (hy : y ∉ Z.patch Z.tile) :
    B.cutoff =ᶠ[𝓝 y] fun _ => (0:ℂ) := by
  filter_upwards [(Z.patch_closed Z.compact Subset.rfl).isOpen_compl.mem_nhds hy]
    with z hz using B.cutoff_zero hz

theorem cutoff_near {D : Set R.space} (hc : B.Covers D) (hy : x ∈ D) :
    B.cutoff =ᶠ[𝓝 x] fun _ => 1 := by
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hc hy)
  filter_upwards [(Z.patch_open isOpen_ball (B.inner_inside i)).mem_nhds hi] with y hy
  obtain ⟨hs,ht⟩ := (Z.patch_mem (B.inner_inside i)).mp hy
  exact (B.cutoff_eq hs).trans (B.mask_one ht)

theorem cutoff_smooth : SmoothScalar h a B.cutoff := by
  let := a.charted
  let := a.real ∞
  intro y
  by_cases hy : y ∈ (a.coord Z.center).source
  · have hc := (contMDiffOn_of_mem_maximalAtlas (a.orientedCover.smooth Z.center)).contMDiffAt
      ((a.coord Z.center).open_source.mem_nhds hy)
    apply ((B.mask_smooth.contMDiff _).comp y hc).congr_of_eventuallyEq
    filter_upwards [(a.coord Z.center).open_source.mem_nhds hy] with z hz using B.cutoff_eq hz
  exact contMDiffAt_const.congr_of_eventuallyEq
    (B.cutoff_off (fun h => hy (Z.patch_inside Subset.rfl h)))

end Zone.Balls

end ANNS.ChapterIII.RegularIntegration
