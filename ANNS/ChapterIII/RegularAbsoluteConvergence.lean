module

public import ANNS.ChapterIII.RegularUniformVariation

/-! # ANNS III.2.96. Absolute convergence of (172) on an arbitrary pure-dimensional analytic subset. -/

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

/-- The integral of the norm in one weighted chart. -/
def absolute (u : ι → s.domain.space → ℝ) (g : Form h a C (p*2)) (i : ι) : ℝ :=
  ∫ z in (s.charts b t i).target,
    ‖weighted (s.charts b t) u (s.densities h a b C t g) i z‖

/-- The corresponding contribution to (172). -/
def term (u : ι → s.domain.space → ℝ) (g : Form h a C (p*2)) (i : ι) : ℂ :=
  chartIntegral (s.charts b t i) volume (s.densities h a b C t g i) (u i)

theorem norm_term (u : ι → s.domain.space → ℝ) (g : Form h a C (p*2)) (i : ι) :
    ‖s.term h a b C t u g i‖ ≤ s.absolute h a b C t u g i :=
  norm_integral_le_integral_norm _

variable (ha : AnalyticSubset R A) (hp : ∀ z, localDim (subspace R A) z = p)
    (hw : Weights (s.charts b t) u) (f : Test h a C K (p*2))

include ha hp hw in
theorem absolute_convergence :
    Summable (s.absolute h a b C t u f.val) := by
  let L : Set R.space := (carrier h a C K f : Set R.space) ∩ A
  have hl : IsCompact L := (carrier h a C K f).isCompact.inter_right (analytic_closed ha)
  apply hw.convergence («π» := s.project) (b := s.densities h a b C t f.val)
    (fun i => s.density_integrable h a b C f.val (t i)) hl
  · intro x hx
    obtain ⟨Z,c,r,hr,he,hz⟩ := zone_at h a ha hp hx.2
    refine ⟨Z.patch Z.tile,hz,?_⟩
    have hs : closedBall c r ⊆ Z.tile := he.ge
    have hv := s.dominates_ball h a b C t ha hw Z f.val hr.le hs
    exact hv.mono (preimage_mono (image_mono he.le))
  · intro i z _ hx
    exact s.density_zero h a b C f.val (t i) z (field_zero h a C K f
      (fun hy => hx ⟨hy,s.mem_set ha _⟩))

include ha hp hw in
theorem summable_term : Summable (s.term h a b C t u f.val) :=
  (s.absolute_convergence h a b C K t ha hp hw f).of_norm_bounded
    (s.norm_term h a b C t u f.val)

/-- The absolutely convergent sum. The partition identity is used later to
identify its value with the sum in every other subordinate partition. -/
def sum (u : ι → s.domain.space → ℝ) (g : Form h a C (p*2)) : ℂ :=
  ∑' i, s.term h a b C t u g i

include ha hp hw in
theorem hasSum : HasSum (s.term h a b C t u f.val) (s.sum h a b C t u f.val) :=
  (s.summable_term h a b C K t ha hp hw f).hasSum

end Param

end ANNS.ChapterIII.RegularIntegration

