module

public import ANNS.ChapterIII.RegularCompactIntegral
public import ANNS.ChapterIII.RegularCompactStokes
public import ANNS.ChapterIII.RegularCurrentMeasures

/-! # ANNS III.2.96. Stokes when the test has compact support on the regular part. -/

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

/-- The Chapter I exterior derivative on the chosen test spaces. -/
def differential (f : Test h a C K k) : Test h a C K (k+1) :=
  letI := h.hausdorff
  letI := a.charted
  letI := a.real ∞
  testDCLM C K f

/-- The degree immediately preceding the top degree of a positive-dimensional
regular part. The order of addition keeps the successor definitional. -/
abbrev prior (p : ℕ) := p.succ * 1 + p

namespace Param

theorem compact_integral (f : Test h a C K (p*2)) (L : Compacts s.domain.space)
    (hf : Supported (coord b) L (s.density h a b C f.val)) :
    letI := s.smooth.hausdorff
    letI := s.sigma b
    letI := charted b
    letI := Atlas.Paired.smooth b ∞
    s.current h a b C K ha hp f =
      OrientedAtlasIntegral.integral (coord b) volume (oriented b) L
        (s.density h a b C f.val) := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  rw [s.current_sum h a b C K ha hp (s.division b)]
  exact (s.division b).compact_value (oriented b) L _
    (s.density_integrable h a b C f.val) hf (s.density_compatible h a b C f.val)

variable (b : s.smooth.chart.atlas.Pure p.succ)
    (hp : ∀ z, localDim (subspace R A) z = p.succ)

theorem stokes_compact (f : Test h a C K (prior p)) (L : Compacts s.domain.space)
    (hf : ∀ x ∉ L, field h a C f.val (s.project x) = 0) :
    s.current h a b C K ha hp (differential h a C K f) = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  obtain ⟨hs,he⟩ := compact_stokes (n := prior p) C s.project
    (s.project_smooth h a b) (coord b) (oriented b) f.val L hf
  exact (s.compact_integral h a b C K ha hp (differential h a C K f) L hs).trans he

end Param

end ANNS.ChapterIII.RegularIntegration
