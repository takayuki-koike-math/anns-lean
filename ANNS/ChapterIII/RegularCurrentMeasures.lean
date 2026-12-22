module

public import ANNS.ChapterIII.RegularCurrentPositive
public import ANNS.ChapterIII.RegularWeightedSeries

/-! # ANNS III.2.96. The regular current has measure coefficients, with no mass on the singular locus. -/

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

namespace Param

theorem measure_coefficients :
    MeasureCoefficients h a C K (regularPart R A) (p * 2) (s.current h a b C K ha hp) := by
  let := borel R.space
  have : BorelSpace R.space := ⟨rfl⟩
  intro f
  let P := s.division b
  let d := fun i => coord b (P.point i)
  let τ := fun i => s.project ∘ (d i).symm
  let F := fun i z => P.weight i ((d i).symm z) • s.density h a b C f.val (P.point i) z
  let ν := fun i => (volume : Measure (Model p)).restrict (d i).target
  have ht (i) : AEMeasurable (τ i) (ν i) :=
    (s.continuous.comp_continuousOn (d i).continuousOn_symm).aemeasurable
      (d i).open_target.measurableSet
  have hi (i) : Integrable (F i) (ν i) := chart_weight_integrable volume (d i)
    _ (s.density_integrable h a b C f.val (P.point i)) (P.weight i)
    (P.weights.continuous i) (P.weights.compact i) (P.weights.inside i)
  have hs : Summable (fun i => ∫ z, ‖F i z‖ ∂ν i) :=
    (s.computes h a b C K P ha hp f).1
  refine ⟨_,weighted_series ht (fun i z => s.mem ((d i).symm z)) hi hs,?_⟩
  intro φ hφ
  rw [s.current_sum h a b C K ha hp P]
  refine tsum_congr fun i => ?_
  unfold chartIntegral Coefficients.weighted
  apply MeasureTheory.integral_congr_ae
  filter_upwards with z
  simp only [F,τ,d,Function.comp_apply,s.density_mul h a b C K hφ f,Complex.real_smul]
  ring

theorem order_zero (f : Test h a C K (p*2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (φ : R.space →ᵇ ℂ) (hφ : SmoothScalar h a φ),
      ‖s.current h a b C K ha hp (mulTest h a C K hφ f)‖ ≤ M * ‖φ‖ :=
  Source.order_zero h a C K (s.measure_coefficients h a b C K ha hp) f

end Param

end ANNS.ChapterIII.RegularIntegration
