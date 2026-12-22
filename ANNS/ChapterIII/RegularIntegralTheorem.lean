module

public import ANNS.ChapterIII.RegularIntegralFormula

/-! # ANNS III.2.96. The closed positive integration current on an analytic subset. -/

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

theorem regular_integral (hle : p ≤ n) :
    IsRegularIntegral h a C K A p (integral h a C K ha hp) := by
  let s := regularParam (example_2_31_i h) ha
  let b := regular_pure (example_2_31_i h) ha hp
  exact ⟨⟨ha,hp,integral_formula h a C K ha hp⟩,s.current_closed h a b C K ha hp,
    s.current_type h a b C K ha hp hle,s.current_positive h a b C K ha hp,
    s.current_weak h a b C K ha hp hle,s.measure_coefficients h a b C K ha hp,
    s.regular_support h a b C K ha hp,s.support_subset h a b C K ha hp,
    s.current_compact h a b C K ha hp⟩

namespace IsRegularIntegral

variable {h a C K} {T₀ T₁ : StrongDual ℂ (Test h a C K (p*2))}

theorem computes (ht : IsRegularIntegral h a C K A p T₀) :
    Formula h a C K ha hp T₀ := by
  obtain ⟨_,_,hf⟩ := ht.formula
  exact hf

theorem eq_integral (ht : IsRegularIntegral h a C K A p T₀) :
    T₀ = integral h a C K ha hp :=
  (formula_iff h a C K ha hp T₀).mp (ht.computes ha hp)

theorem unique (ht : IsRegularIntegral h a C K A p T₀)
    (hu : IsRegularIntegral h a C K A p T₁) : T₀ = T₁ := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  exact (ht.eq_integral ha hp).trans (hu.eq_integral ha hp).symm

end IsRegularIntegral

include ha hp in
theorem theorem_2_96 (hle : p ≤ n) :
    ∃! T : StrongDual ℂ (Test h a C K (p*2)), IsRegularIntegral h a C K A p T :=
  ⟨_,regular_integral h a C K ha hp hle,fun _ ht => ht.unique (regular_integral h a C K ha hp hle)⟩

end ANNS.ChapterIII.RegularIntegration
