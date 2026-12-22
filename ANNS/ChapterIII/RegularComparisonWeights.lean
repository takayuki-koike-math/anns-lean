module

public import ANNS.ChapterIII.RegularComparisonOrientation
public import ANNS.ChapterIII.RegularCountableChange

/-! # ANNS III.2.96. Absolute integrability in the cross comparison. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3880000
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

theorem weighted_integrable :
    letI := charted b
    ∀ i : P.Index, IntegrableOn (fun z =>
      (P.weight i ∘ d.lift) ((d.chart b (P.chart i)).symm z) • s.density h a b C f.val (P.chart i) z)
      (d.chart b (P.chart i)).target volume := by
  let := charted b
  intro i
  apply ((s.weighted_integrable h a b C f.val _ P i).mono_set
    (show (d.chart b (P.chart i)).target ⊆ (coord b (P.chart i)).target from
      fun _ hz => hz.1)).congr_fun _ (d.chart b (P.chart i)).open_target.measurableSet
  intro z hz
  simp only [Function.comp_apply,d.chart_symm b _ hz]

theorem mixed_integrable :
    letI := charted b
    ∀ (j : Q.Index) (i : P.Index), IntegrableOn
      (fun z => (Q.weight j ((coord c (Q.point j)).symm z) *
        (P.weight i ∘ d.lift) ((coord c (Q.point j)).symm z)) •
          u.density h a c C f.val (Q.point j) z) (coord c (Q.point j)).target volume := by
  let := charted b
  intro j i
  obtain ⟨M,hM⟩ := (P.weight i).property.continuous.bounded_above_of_compact_support (P.compact i)
  exact chart_bounded_factor
    (chart_weight_integrable volume _ _ (u.density_integrable h a c C f.val (Q.point j)) _
      (Q.weights.continuous j) (Q.weights.compact j) (Q.weights.inside j))
    ((P.weight i).property.continuous.comp d.lift_continuous) (fun _ => hM _)

theorem value_chart :
    letI := charted b
    s.current h a b C K f = finiteIntegral volume (fun i => d.chart b (P.chart i))
      (fun i => s.density h a b C f.val (P.chart i)) (fun i => P.weight i ∘ d.lift) := by
  let := charted b
  rw [s.current_eq h a b C K,s.value_sum h a b C f.val _ P (s.density_supported h a b C K f)]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold chartIntegral
  rw [← setIntegral_congr_set (d.chart_conull b (P.chart i))]
  apply setIntegral_congr_fun (d.chart b (P.chart i)).open_target.measurableSet
  intro z hz
  simp only [Function.comp_apply,d.chart_symm b _ hz]

end Match

end ANNS.ChapterIII.RegularIntegration

