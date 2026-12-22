import ANNS.ChapterIII.RegularIntegration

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

example (hle : p ≤ n) :
    PureCurrent h a C K (n-p) (n-p) (p * 2) (s.current h a b C K ha hp) :=
  s.current_type h a b C K ha hp hle

example : PositiveCurrent h a C K p (s.current h a b C K ha hp) :=
  s.current_positive h a b C K ha hp

example (hle : p ≤ n) (f : Test h a C K (p * 2)) (hf : Weak h a C p f.val) :
    0 ≤ s.current h a b C K ha hp f :=
  s.current_weak h a b C K ha hp hle f hf

example : supportedOn h a C K (regularPart R A) (p * 2) (s.current h a b C K ha hp) :=
  s.regular_support h a b C K ha hp

example (hc : IsCompact A) :
    compactSupport h a C K (p*2) (s.current h a b C K ha hp) :=
  s.current_compact h a b C K ha hp hc

example :
    MeasureCoefficients h a C K (regularPart R A) (p*2) (s.current h a b C K ha hp) :=
  s.measure_coefficients h a b C K ha hp

example (f : Test h a C K (p*2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (φ : R.space →ᵇ ℂ) (hφ : SmoothScalar h a φ),
      ‖s.current h a b C K ha hp (mulTest h a C K hφ f)‖ ≤ M * ‖φ‖ :=
  s.order_zero h a b C K ha hp f

example (f : Test h a C K (p*2)) (P : Division (coord b)) :
    Summable (s.absolute h a b C P.point P.weight f.val) ∧
      HasSum (s.term h a b C P.point P.weight f.val) (s.current h a b C K ha hp f) :=
  s.computes h a b C K P ha hp f

#print axioms ANNS.ChapterIII.RegularIntegration.Param.computes
#print axioms ANNS.ChapterIII.RegularIntegration.Param.absolute_convergence
#print axioms ANNS.ChapterIII.RegularIntegration.Param.uniform_variation
#print axioms ANNS.ChapterIII.RegularIntegration.Param.current_type
#print axioms ANNS.ChapterIII.RegularIntegration.Param.current_weak
#print axioms ANNS.ChapterIII.RegularIntegration.Param.measure_coefficients
#print axioms ANNS.ChapterIII.RegularIntegration.Param.order_zero

end ANNS.ChapterIII.RegularIntegration
