module

public import ANNS.ChapterIII.CycleChartStokes
public import ANNS.ChapterIII.RegularCurrentClosed

/-! # ANNS III.2.96 and 100. Local Stokes for an arbitrary closed current. -/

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
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source (Extension extension)
variable {Ω : Opens (H n)} (q : R.space)

theorem closed_chart_stokes {T : StrongDual ℂ (Test h a C K (p*2))}
    (ht : Closed h a C K (p*2) T) (hp : 0 < p) (ho : (Ω : Set (H n)) ⊆ (a.coord q).target)
    (η : Field (Bidegree.Test Ω) n) :
    ∃ f : Test h a C K (p*2), Extension h a C K q
      (onTests Ω .hol η + onTests Ω .anti η) f ∧ T f = 0 := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨g,hg⟩ := extension (r := prior p) h a C K q ho η
    refine ⟨testDCLM C K g,?_,?_⟩
    · obtain ⟨hk,hs⟩ := Frame.support_form (d := prior p) η
      have hw := ChartTest.testD_extend (a.coord q) (a.orientedCover.smooth q)
        (Frame.form (prior p) η) C K (Frame.smooth η) (hs.trans ho) hk g hg
      rw [Frame.form_d] at hw
      exact hw
    have hc : ∀ j,currentD (p := prior p) C K j T = 0 := ht
    have he := DFunLike.congr_fun (hc 1) g
    rw [currentD_apply] at he
    simp at he
    exact he

end ANNS.ChapterIII.RegularIntegration
