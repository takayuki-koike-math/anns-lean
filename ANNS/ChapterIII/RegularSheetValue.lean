module

public import ANNS.ChapterIII.RegularSheetChart
public import ANNS.ChapterIII.SeriesFormula
public import ANNS.ChapterIII.RegularStokes
public import ANNS.ChapterI.SingleChartIntegral

/-! # ANNS III.2.100. Single-chart formula on the regular locus by the Chapter I atlas integral. -/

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
variable {R T : LocRingSpC} {x : R.space}  {n m k p : ℕ}
    {A B : Set R.space}
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral
open ManifoldSimplexCurrents ManifoldExteriorDerivative
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Centers Form Test basis localForm)
variable (s : Param R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Bidegree
open ComplexGeometry.AnalyticGeometry.Integration.Source
open ComplexGeometry.AnalyticGeometry.Integration.Restriction
open scoped TensorProduct
variable {Ω U V D : Opens (H n)} (q : R.space)
    (W : Window h a q Ω U) (y : s.domain.space) (w : s.domain.space → ℝ)

namespace Param


variable {s h a b q y}

theorem SheetChart.value (hh : s.SheetChart h a b q y U)
    (ha : AnalyticSubset R A) (hp : ∀ z,localDim (subspace R A) z = p)
    (W : Window h a q Ω U) {η : Field (Bidegree.Test Ω) n} {f : Test h a C K (p*2)}
    (he : Extension h a C K q η f) :
    s.current h a b C K ha hp f = ∫ z in (coord b y).target,s.density h a b C f.val y z := by
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  let L : Compacts s.domain.space := ⟨s.overWindow h a q W,hh.compact W⟩
  have hs : Supported (coord b) L (s.density h a b C f.val) :=
    s.extension_supported h a b C K q W he
  have hi : (L : Set s.domain.space) ⊆ (coord b y).source := by
    rw [Atlas.Paired.source]
    exact hh.upstairs W
  exact (s.compact_integral h a b C K ha hp f L hs).trans
    (OrientedAtlasIntegral.integral_eq_chart (coord b) volume (oriented b) L _
      (s.density_integrable h a b C f.val) hs (s.density_compatible h a b C f.val) y hi)

end Param

end ANNS.ChapterIII.RegularIntegration
