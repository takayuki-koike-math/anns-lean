module

public import ANNS.ChapterIII.AnalyticIntegral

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

variable {h a C K} {T : StrongDual ℂ (Test h a C K (p*2))}

include ha hp in
theorem of_source_integral (ht : IsIntegral h a C K A p T) :
    IsRegularIntegral h a C K A p T :=
  { ht.toRegular with formula := ⟨ha,hp,ht.toRegular.computes ha hp⟩ }

include s b in
theorem IsRegularIntegral.of_match (ht : IsRegularIntegral h a C K A p T) :
    IsIntegral h a C K A p T := by
  obtain ⟨ha,hp,_⟩ := ht.formula
  have hc := (s.computes_iff h a b C K T).mpr (ht.eq_current s b)
  have he := (computes_iff_formula s h a b C K ha hp T).mp hc
  exact { IsIntegral.of_regular ht with formula := ⟨ha,hp,he⟩ }

include ha hp s b in
theorem proper_iff :
    IsIntegral h a C K A p T ↔ IsRegularIntegral h a C K A p T :=
  ⟨of_source_integral ha hp,fun ht => ht.of_match s b⟩

end ANNS.ChapterIII.RegularIntegration


