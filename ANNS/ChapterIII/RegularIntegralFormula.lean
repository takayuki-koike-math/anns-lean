module

public import ANNS.ChapterIII.RegularCurrentClosed

/-! # ANNS III.2.96. Absolute convergence and uniqueness in the original formula (172). -/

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

/-- Integration on the regular locus, in any subordinate partition of unity. -/
def Formula (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
    (T : StrongDual ℂ (Test h a C K (p*2))) : Prop :=
  let s := regularParam (example_2_31_i h) ha
  let b := regular_pure (example_2_31_i h) ha hp
  ∀ (P : Division (coord b)) (f : Test h a C K (p*2)),
    Summable (s.absolute h a b C P.point P.weight f.val) ∧
      HasSum (s.term h a b C P.point P.weight f.val) (T f)

def integral (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p) :
    StrongDual ℂ (Test h a C K (p*2)) :=
  (regularParam (example_2_31_i h) ha).current h a
    (regular_pure (example_2_31_i h) ha hp) C K ha hp

theorem integral_formula : Formula h a C K ha hp (integral h a C K ha hp) :=
  fun P f => (regularParam (example_2_31_i h) ha).computes h a
    (regular_pure (example_2_31_i h) ha hp) C K P ha hp f

theorem formula_iff (T : StrongDual ℂ (Test h a C K (p*2))) :
    Formula h a C K ha hp T ↔ T = integral h a C K ha hp := by
  refine ⟨fun ht => ?_,fun he => he.symm ▸ integral_formula h a C K ha hp⟩
  let P := (regularParam (example_2_31_i h) ha).division (regular_pure (example_2_31_i h) ha hp)
  apply ContinuousLinearMap.ext
  intro f
  exact (ht P f).2.unique (integral_formula h a C K ha hp P f).2

/-- The assertions of III.2.96 and the stronger regular-locus support
and measure properties. The integral is characterized by (172). -/
structure IsRegularIntegral (A : Set R.space) (p : ℕ)
    (T : StrongDual ℂ (Test h a C K (p*2))) : Prop where
  formula : ∃ (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p),
    Formula h a C K ha hp T
  closed : Closed h a C K (p*2) T
  bidegree : PureCurrent h a C K (n-p) (n-p) (p*2) T
  positive : PositiveCurrent h a C K p T
  weak : ∀ f : Test h a C K (p*2), Weak h a C p f.val → 0 ≤ T f
  measures : MeasureCoefficients h a C K (regularPart R A) (p*2) T
  regular : supportedOn h a C K (regularPart R A) (p*2) T
  support : supportedOn h a C K A (p*2) T
  compact : IsCompact A → compactSupport h a C K (p*2) T

end ANNS.ChapterIII.RegularIntegration
