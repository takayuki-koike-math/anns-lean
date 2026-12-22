module

public import ANNS.ChapterIII.RegularComparisonCharts

/-! # ANNS III.2.96. Comparison of the two oriented densities on each overlap. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3560000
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

def switchMap := (d.chart b x).symm.trans (coord c y)

variable {z : Model p}

theorem switch_join (hz : z ∈ (d.switchMap b c x y).source) :
    Atlas.Paired.join p z ∈ (d.switchC b c x y).source :=
  ⟨⟨hz.1.1.2,hz.1.2⟩,hz.2.1⟩

theorem switch_eq :
    ⇑(d.switchMap b c x y) =
      (Atlas.Paired.join p).symm ∘ (d.switchC b c x y) ∘ Atlas.Paired.join p := rfl

theorem switch_diff (hz : z ∈ (d.switchMap b c x y).source) :
    DifferentiableAt ℝ (d.switchMap b c x y) z := by
  have hd := ((d.switch_hol b c x y).forward _ (d.switch_join b c x y hz)).differentiableAt
  rw [d.switch_eq b c x y]
  exact (Atlas.Paired.join p).symm.differentiableAt.comp z
    ((hd.restrictScalars ℝ).comp z (Atlas.Paired.join p).differentiableAt)

theorem switch_positive (hz : z ∈ (d.switchMap b c x y).source) :
    0 < (fderiv ℝ (d.switchMap b c x y) z).det := by
  have hm := d.switch_join b c x y hz
  have hf := d.switch_hol b c x y
  have hd := (hf.forward _ hm).differentiableAt
  have hp := Jacobian.positive_det hd (hf.det_ne hm)
  let e := Atlas.Paired.join p
  have hc := e.symm.hasFDerivAt.comp z ((hd.restrictScalars ℝ).hasFDerivAt.comp z e.hasFDerivAt)
  rw [d.switch_eq b c x y,hc.fderiv]
  exact hp.trans_eq (LinearMap.det_conj
    (fderiv ℝ (d.switchC b c x y) (e z)).toLinearMap e.symm.toLinearEquiv).symm

theorem switch_projects (hz : z ∈ (d.switchMap b c x y).source) :
    s.project ((coord b x).symm z) =
      u.project ((coord c y).symm (d.switchMap b c x y z)) := by
  rw [← d.chart_symm b x hz.1,d.project_lift]
  exact congrArg u.project ((coord c y).left_inv hz.2).symm

theorem switch_density (g : Form h a C (p*2)) (hz : z ∈ (d.switchMap b c x y).source) :
    s.density h a b C g x z =
      (fderiv ℝ (d.switchMap b c x y) z).det •
        u.density h a c C g y (d.switchMap b c x y z) := by
  let q := s.project ((coord b x).symm z)
  let e := d.switchMap b c x y
  have hs : z ∈ (coord b x).target := hz.1.1
  have ht : e z ∈ (coord c y).target := (e.map_source hz).1
  have hq : u.project ((coord c y).symm (e z)) ∈ (a.coord q).source := by
    rw [← d.switch_projects b c x y hz]
    exact a.mem q
  have he : s.view h a b x q =ᶠ[𝓝 z] u.view h a c y q ∘ e := by
    filter_upwards [e.open_source.mem_nhds hz] with w hw
    exact congrArg (a.coord q) (d.switch_projects b c x y hw)
  have hd := (u.view_diff h a c y q ht hq).hasFDerivAt.comp z
    (d.switch_diff b c x y hz).hasFDerivAt
  rw [s.density_chart h a b C x q g hs (a.mem q),
    u.density_chart h a c C y q g ht hq,he.eq_of_nhds,he.fderiv_eq,hd.fderiv]
  exact OrientedTopForm.pullback_coefficient (basis p)
    (((localForm h a C g q (u.view h a c y q (e z))).compContinuousLinearMap
      (fderiv ℝ (u.view h a c y q) (e z))).toAlternatingMap)
    (fderiv ℝ e z).toLinearMap

end Match

end ANNS.ChapterIII.RegularIntegration
