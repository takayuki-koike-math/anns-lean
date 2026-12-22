module

public import ANNS.ChapterIII.RegularChartCutoff
public import ANNS.ChapterI.ManifoldExteriorPullbackSmooth

/-! # ANNS III.2.96. Exterior differentiation and scalar multiplication of ambient test forms. -/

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

theorem differential_coord (f : Test h a C K k) (q : R.space) {z : H n}
    (hz : z ∈ (a.coord q).target) :
    localForm h a C (differential h a C K f).val q z =
      extDeriv (localForm h a C f.val q) z := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  change coordinate (a.coord q) (scalarForm C (smoothD C f.val)) z = _
  rw [smoothD_scalarForm]
  exact (ManifoldExteriorDerivative.pullback_d C (a.coord q).symm (scalarForm C f.val)
    (a.coord q).open_target (contMDiffOn_symm_of_mem_maximalAtlas (a.orientedCover.smooth q))
    (coordinate_smooth C f.val) hz).symm

theorem differential_sub (f g : Test h a C K k) :
    differential h a C K (f-g) = differential h a C K f - differential h a C K g := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  exact map_sub (testDCLM C K) f g

theorem field_sub (f g : Test h a C K k) (x : R.space) :
    field h a C (f-g).val x = field h a C f.val x - field h a C g.val x := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  unfold field scalarForm
  rw [← map_sub]
  congr 1
  let D := C.formCover (Fin k)
  let j := (D.covers x).choose
  exact map_sub (D.localEvaluation j x (D.covers x).choose_spec) f.val.val g.val.val

variable {φ : R.space → ℂ} (hφ : SmoothScalar h a φ)

theorem field_mul (f : Test h a C K k) (x : R.space) :
    field h a C (mulTest h a C K hφ f).val x = φ x • field h a C f.val x := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  unfold field scalarForm mulTest
  rw [SmoothBundle.CoordinateCover.testMultiply_glue,map_smul]

theorem coordinate_mul (f : Test h a C K k) (q : R.space) (z : H n) :
    localForm h a C (mulTest h a C K hφ f).val q z =
      φ ((a.coord q).symm z) • localForm h a C f.val q z := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  unfold localForm coordinate scalarForm mulTest
  rw [SmoothBundle.CoordinateCover.testMultiply_glue,map_smul]
  rfl

end ANNS.ChapterIII.RegularIntegration





