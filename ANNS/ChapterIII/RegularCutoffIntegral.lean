module

public import ANNS.ChapterIII.RegularChargedMass

/-! # ANNS III.2.96. The integral error tends to zero with the (2p−1)-dimensional content. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4670000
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

theorem majorant_current (P : Division (coord b)) (f : Test h a C K (p*2))
    {H : P.Index → Model p → ℝ} (hh : Majorant H)
    (hd : ∀ j z, z ∈ (s.charts b P.point j).target →
      ‖weighted (s.charts b P.point) P.weight
        (s.densities h a b C P.point f.val) j z‖ ≤ H j z) :
    ‖s.current h a b C K ha hp f‖ ≤ Majorant.total H := by
  have hi := P.weights.weighted_integrable
    (b := s.densities h a b C P.point f.val)
    (fun i => s.density_integrable h a b C f.val (P.point i))
  obtain ⟨hs,hb⟩ := hh.convergence hi hd
  obtain ⟨ht,he⟩ := s.computes h a b C K P ha hp f
  rw [← he.tsum_eq]
  exact (norm_tsum_le_tsum_norm he.summable.norm).trans
    ((he.summable.norm.tsum_le_tsum (s.norm_term h a b C P.point P.weight f.val) ht).trans hb)

variable (b : s.smooth.chart.atlas.Pure p.succ) (hp : ∀ z, localDim (subspace R A) z = p.succ)
    (Z : Zone h a A p.succ)

/-- Neither the number, the radii, nor the multiplicity of the balls enter
the constant. -/
theorem cutoff_integral (f : Test h a C K (prior p)) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (κ : Type) [Fintype κ] (B : Z.Balls κ),
      ‖s.current h a b C K ha hp (differential h a C K (B.trim C K f))‖ ≤
        N * ∑ i, B.radius i ^ (p*2+1) := by
  obtain ⟨M,hm,hf⟩ := Z.trim_frame C K f
  have hn := Z.control.rate_nonneg
  refine ⟨M * Z.control.rate * 2^(p.succ*2),by positivity,fun κ _ B => ?_⟩
  let P := s.division b
  obtain ⟨hc,he⟩ := s.totalCost_bound h a P.point ha b Z B P.weights hm
  exact (s.majorant_current h a b C K ha hp P _ hc
    (s.weighted_cost h a C K P.point b Z B P.weights f hc (hf κ B))).trans he

end Param

end ANNS.ChapterIII.RegularIntegration
