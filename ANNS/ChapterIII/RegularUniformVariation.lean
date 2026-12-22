module

public import ANNS.ChapterIII.RegularCompactZone

/-! # ANNS III.2.96. Uniform bounds on subballs for a differential form on the ambient manifold. -/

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

namespace Param

variable (ha : AnalyticSubset R A) (hw : Weights (s.charts b t) u)
    (Z : Zone h a A p) (g : Form h a C (p*2)) {c : H n} {r M : ℝ}

include ha hw in
theorem dominates_ball (hr : 0 ≤ r) (hs : closedBall c r ⊆ Z.tile) :
    Dominated (s.charts b t)
      (weighted (s.charts b t) u (s.densities h a b C t g))
      (s.project ⁻¹' Z.patch (closedBall c r)) := by
  obtain ⟨N,hn,hb⟩ := s.density_bound h a b C t Z.center g Z.compact Z.inside
  apply hw.dominated (s.coordinates h a b t Z.center) Z.control
    (s.injective_chart h a Z.center)
    ((Z.patch_closed (isCompact_closedBall c r) hs).preimage s.continuous)
    (Z.subset_window s hs) (Z.maps s ha hs) hr hn
  intro i z hz hx
  exact hb i z hz (Z.subset_window s hs hx) (hs (Z.coord_mem hs hx))

include ha hw in
theorem variation_of_bound (hr : 0 ≤ r) (hs : closedBall c r ⊆ Z.tile) (hc : 0 ≤ M)
    (hg : ∀ x ∈ closedBall c r, ∀ L : H p →L[ℂ] H n,
      ‖localForm h a C g Z.center x (fun i => L (paired p i))‖ ≤ M * J L) :
    Summable (variation (s.charts b t) u (s.densities h a b C t g)
      (s.project ⁻¹' Z.patch (closedBall c r))) ∧
    (∑' i, variation (s.charts b t) u (s.densities h a b C t g)
      (s.project ⁻¹' Z.patch (closedBall c r)) i) ≤ M * (Z.control.rate * r^(p*2)) := by
  apply hw.variation_bound (s.coordinates h a b t Z.center) Z.control
    (s.injective_chart h a Z.center)
    ((Z.patch_closed (isCompact_closedBall c r) hs).preimage s.continuous)
    (Z.subset_window s hs) (Z.maps s ha hs) hr hc
    (fun i => s.density_integrable h a b C g (t i))
  intro i z hz hx
  change ‖s.densities h a b C t g i z‖ ≤ _
  rw [s.eval h a b C t Z.center g i hz (Z.subset_window s hs hx)]
  exact hg _ (Z.coord_mem hs hx) _

include ha hw in
theorem uniform_variation :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ (c : H n) (r : ℝ), 0 ≤ r → closedBall c r ⊆ Z.tile →
      (∑' i, variation (s.charts b t) u (s.densities h a b C t g)
        (s.project ⁻¹' Z.patch (closedBall c r)) i) ≤ N * r^(p*2) := by
  obtain ⟨N,hn,hb⟩ := gram_compact Z.compact
    ((Source.local_smooth h a C g Z.center).continuousOn.mono Z.inside)
  refine ⟨N * Z.control.rate, mul_nonneg hn Z.control.rate_nonneg, fun c r hr hs => ?_⟩
  rw [mul_assoc]
  exact (s.variation_of_bound h a b C t ha hw Z g hr hs hn
    (fun x hx => hb x (hs hx))).2

end Param

end ANNS.ChapterIII.RegularIntegration


