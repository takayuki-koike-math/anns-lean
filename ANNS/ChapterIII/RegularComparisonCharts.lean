module

public import ANNS.ChapterIII.RegularComparisonIso

/-! # ANNS III.2.96. Charts from the proper source on the intrinsic manifold of integration. -/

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
namespace Match

variable {s u} (d : Match s u) [Nonempty (regularPart R A)]
  (x : s.domain.space) (y : u.domain.space)

def chart := d.lift.trans (coord b x)

theorem chart_source (v : u.domain.space) :
    v ∈ (d.chart b x).source ↔ d.lift v ∈ (coord b x).source :=
  ⟨fun hv => hv.2,fun hv => ⟨d.lift_source _,hv⟩⟩

theorem chart_target {z : Model p} :
    z ∈ (d.chart b x).target ↔ z ∈ (coord b x).target ∧ (coord b x).symm z ∈ s.good := by
  rw [chart,OpenPartialHomeomorph.trans_target,d.lift_target]
  rfl

theorem chart_conull :
    (d.chart b x).target =ᵐ[volume] (coord b x).target := by
  filter_upwards [s.paired_ae b x] with z hz
  exact (d.chart_target b x).trans ⟨And.left,fun hy => ⟨hy,hz hy⟩⟩

theorem chart_symm {z : Model p} (hz : z ∈ (d.chart b x).target) :
    d.lift ((d.chart b x).symm z) = (coord b x).symm z := d.lift.right_inv hz.2

def switchC := (d.lift.trans (b.coord x)).symm.trans (c.coord y)

theorem switch_hol :
    Biholomorphic (d.switchC b c x y) (d.switchC b c x y).symm
      (d.switchC b c x y).source (d.switchC b c x y).target := by
  let g := d.switchC b c x y
  refine ⟨g.open_source,g.open_target,?_,?_,g.mapsTo,g.symm.mapsTo,
    fun _ hz => g.left_inv hz,fun _ hz => g.right_inv hz⟩
  · intro z hz
    have hs : z ∈ (b.coord x).target := hz.1.1
    have ht : d.lift.symm ((b.coord x).symm z) ∈ (c.coord y).source := hz.2
    have hg : (b.coord x).symm z ∈ s.good := d.lift_target.le hz.1.2
    have he := ((Atlas.coordinates (b.admitted x) (c.admitted y)
      ((b.coord x).map_target hs) ht).mp (d.retract_regular hg)).2
    change AnalyticAt ℂ _ (b.coord x ((b.coord x).symm z)) at he
    rw [(b.coord x).right_inv hs] at he
    exact he
  · intro z hz
    have ht : z ∈ (c.coord y).target := hz.1
    have hs : d.lift ((c.coord y).symm z) ∈ (b.coord x).source := hz.2.2
    have he := ((Atlas.coordinates (c.admitted y) (b.admitted x)
      ((c.coord y).map_target ht) hs).mp (d.lift_regular _)).2
    change AnalyticAt ℂ _ (c.coord y ((c.coord y).symm z)) at he
    rw [(c.coord y).right_inv ht] at he
    exact he

end Match

end ANNS.ChapterIII.RegularIntegration

