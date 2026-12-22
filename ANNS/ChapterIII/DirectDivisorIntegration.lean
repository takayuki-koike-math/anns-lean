module

public import ANNS.ChapterIII.RegularDivisorCurrent

/-! # ANNS III.2.98. Identification with the intrinsic locally finite sum. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3180000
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
open DivisorCurrent
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (supp)
variable (P : Weil.Component R) (D : Weil.Divisor R)

theorem prime_terms : Terms h a C K (primeFamily h a C K) :=
  fun P => IsIntegral.of_regular (prime_integral h a C K P)

theorem divisor_isIntegral : IsDivisorIntegral h a C K D (divisor h a C K D) :=
  ((prime_terms h a C K).active D).isDivisorIntegral

variable {h a C K D} {U : StrongDual ℂ (Test h a C K ((n-1)*2))}

theorem isDivisorIntegral_iff :
    IsDivisorIntegral h a C K D U ↔ DivisorIntegral h a C K D U := by
  constructor
  · intro ht
    rw [divisor_eq h a C K D ht]
    exact divisor_integral h a C K D
  intro ht
  rw [ht.eq]
  exact divisor_isIntegral h a C K D

theorem isDivisorIntegral_iff_formula :
    IsDivisorIntegral h a C K D U ↔ DivisorFormula h a C K D U :=
  ⟨fun ht => (isDivisorIntegral_iff.mp ht).formula,
    fun hf => ((divisor_formula_iff h a C K D U).mp hf).symm ▸ divisor_isIntegral h a C K D⟩

end ANNS.ChapterIII.RegularIntegration
