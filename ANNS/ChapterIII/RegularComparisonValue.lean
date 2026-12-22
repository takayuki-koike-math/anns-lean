module

public import ANNS.ChapterIII.RegularComparisonWeights

/-! # ANNS III.2.96. Comparison of the countable regular integral with a proper source. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 5020000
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
namespace Match

variable {s u} (d : Match s u) [Nonempty (regularPart R A)]
  (x : s.domain.space) (y : u.domain.space)
variable (f : Test h a C K (p*2))
    (P : s.Weights b (s.pulledCarrier h a C K f)) (Q : Division (coord c))

include d P in
theorem evaluates :
    HasSum (u.term h a c C Q.point Q.weight f.val) (s.current h a b C K f) := by
  let := charted b
  rw [d.value_chart h a b C K f P]
  refine finite_countable volume (fun i => d.chart b (P.chart i))
    (fun j => coord c (Q.point j)) (fun i => s.density h a b C f.val (P.chart i))
    (fun j => u.density h a c C f.val (Q.point j))
    (u.project ⁻¹' (carrier h a C K f : Set R.space)) (fun i => P.weight i ∘ d.lift)
    Q.weight ?_ ?_ ?_ Q.weights.continuous Q.weights.nonneg Q.one ?_
    (d.weighted_integrable h a b C K f P) (d.mixed_integrable h a b c C K f P Q) ?_ ?_ ?_
  · intro i v hv
    exact (d.chart_source b _ v).mpr (P.subordinate i (subset_tsupport (P.weight i) hv))
  · exact fun j _ hv => Q.weights.inside j (subset_tsupport _ hv)
  · intro v hv
    apply P.sum_eq_one
    change s.project (d.lift v) ∈ carrier h a C K f
    rwa [d.project_lift]
  · exact fun j z _ hz => u.density_zero h a c C f.val (Q.point j) z
      (Param.field_zero h a C K f hz)
  · exact fun i j _ hz => (d.switch_diff b c (P.chart i) (Q.point j) hz).differentiableWithinAt
  · exact fun i j _ hz => d.switch_positive b c (P.chart i) (Q.point j) hz
  · exact fun i j _ hz => d.switch_density h a b c C (P.chart i) (Q.point j) f.val hz

omit [Nonempty (regularPart R A)] in
include d in
theorem compare : s.current h a b C K = u.current h a c C K ha hp := by
  cases isEmpty_or_nonempty (regularPart R A)
  · rw [s.empty_current h a b C K]
    symm
    apply ContinuousLinearMap.ext
    intro f
    exact u.current_zero h a c C K ha hp f fun y => isEmptyElim (⟨u.project y,u.mem y⟩ : regularPart R A)
  let := charted b
  apply ContinuousLinearMap.ext
  intro f
  obtain ⟨P,_⟩ := s.positive_weights b (s.pulledCarrier h a C K f)
  exact (d.evaluates h a b c C K f P (u.division c)).unique
    (u.computes h a c C K (u.division c) ha hp f).2

end Match

end ANNS.ChapterIII.RegularIntegration
