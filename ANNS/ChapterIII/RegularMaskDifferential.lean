module

public import ANNS.ChapterIII.RegularTestDifferential

/-! # ANNS III.2.96. Coordinate expression and support of a differentiated cut-off test form. -/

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

def trim (f : Test h a C K k) := mulTest h a C K B.cutoff_smooth f

theorem trim_coord (f : Test h a C K k) {z : H n} (hz : z ∈ (a.coord Z.center).target) :
    localForm h a C (differential h a C K (B.trim C K f)).val Z.center z =
      extDeriv (B.mask • localForm h a C f.val Z.center) z := by
  rw [differential_coord h a C K _ Z.center hz]
  apply Filter.EventuallyEq.extDeriv_eq
  filter_upwards [(a.coord Z.center).open_target.mem_nhds hz] with y hy
  rw [trim,coordinate_mul,B.cutoff_coord hy]
  rfl

theorem trim_off (f : Test h a C K k) {y : R.space} (hy : y ∉ Z.patch Z.tile) :
    field h a C (differential h a C K (B.trim C K f)).val y = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  have hs : (B.trim C K f).val ∈ (C.formCover (Fin k)).supported (Z.patch Z.tile) := by
    intro x hx
    change (C.formCover (Fin k)).glue (B.trim C K f).val x = 0
    unfold trim mulTest
    rw [SmoothBundle.CoordinateCover.testMultiply_glue,B.cutoff_zero hx,zero_smul]
  have he := smoothD_supported C (Z.patch_closed Z.compact Subset.rfl) _ hs y hy
  change (C.formCover (Fin (k+1))).glue (smoothD C (B.trim C K f).val) y = 0 at he
  change field h a C (smoothD C (B.trim C K f).val) y = 0
  unfold field scalarForm
  rw [he,map_zero]

end Zone.Balls

end ANNS.ChapterIII.RegularIntegration

