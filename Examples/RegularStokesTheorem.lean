import ANNS.ChapterIII.RegularStokesTheorem

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.RegularIntegration
open scoped Classical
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

include ha hp in
example (hle : p ≤ n) :
    ∃! T : StrongDual ℂ (Test h a C K (p*2)), IsRegularIntegral h a C K A p T :=
  theorem_2_96 h a C K ha hp hle

example : Formula h a C K ha hp (integral h a C K ha hp) :=
  integral_formula h a C K ha hp

example (hle : p ≤ n) : Closed h a C K (p*2) (integral h a C K ha hp) :=
  (regular_integral h a C K ha hp hle).closed

example (hle : p ≤ n) :
    MeasureCoefficients h a C K (regularPart R A) (p*2) (integral h a C K ha hp) :=
  (regular_integral h a C K ha hp hle).measures

example (T₀ : StrongDual ℂ (Test h a C K (p*2))) (ht : IsRegularIntegral h a C K A p T₀) :
    T₀ = integral h a C K ha hp :=
  ht.eq_integral ha hp

end ANNS.ChapterIII.RegularIntegration
