module

public import ANNS.ChapterIII.RegularSourceDimension
public import ANNS.ChapterIII.RegularIntegralComparison

/-! # ANNS III.2.96. Characterization by a pure model, without assuming target purity. -/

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
variable (s : Source R A) (u : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p) (c : u.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)
open Metric
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (field carrier)
variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)

theorem current_eq_regular :
    s.current h a b C K = integral h a C K ha (pure_downstairs s h b ha) :=
  source_eq_integral s h a b C K ha _

include ha in
theorem of_pure_model (hle : p ≤ n) :
    IsRegularIntegral h a C K A p (s.current h a b C K) := by
  rw [current_eq_regular s h a b C K ha]
  exact regular_integral h a C K ha _ hle

include ha in
theorem model_formula_iff (hle : p ≤ n) (T : StrongDual ℂ (Test h a C K (p*2))) :
    s.Computes h a b C K T ↔ IsRegularIntegral h a C K A p T := by
  rw [s.computes_iff h a b C K]
  exact ⟨fun e => e.symm ▸ of_pure_model s h a b C K ha hle,
    fun ht => ht.eq_current s b⟩

end ANNS.ChapterIII.RegularIntegration
