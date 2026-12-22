module

public import ANNS.ChapterIII.RegularComparisonValue

/-! # ANNS III.2.96. The two constructions give exactly the same current. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3590000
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

theorem source_eq_integral :
    s.current h a b C K = integral h a C K ha hp := by
  obtain ⟨d⟩ := canonical_match s ha (example_2_31_i h)
  exact d.compare h a b (regular_pure (example_2_31_i h) ha hp) C K ha hp

theorem computes_iff_formula (T : StrongDual ℂ (Test h a C K (p*2))) :
    s.Computes h a b C K T ↔ Formula h a C K ha hp T := by
  rw [s.computes_iff h a b C K,formula_iff,source_eq_integral s h a b C K ha hp]

variable {h a C K} {T : StrongDual ℂ (Test h a C K (p*2))}

theorem IsRegularIntegral.eq_current (ht : IsRegularIntegral h a C K A p T) :
    T = s.current h a b C K := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  exact (ht.eq_integral ha hp).trans (source_eq_integral s h a b C K ha hp).symm

end ANNS.ChapterIII.RegularIntegration
