module

public import ANNS.ChapterIII.RegularSliceDensity

/-! # ANNS III.2.99. Fiber integrals with multiplicities and absolute values on one chart. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3580000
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
open ANNS.ChapterIII.Slicing (row SumIntegral reindex)
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Integration.Source
  (Horizontal horizontal horizontal_eval base)
namespace Param

variable (P : Division (coord b)) (q : R.space) (L : H n →L[ℂ] H p) (ψ : H n → ℂ)
    {f : Test h a C K (p*2)} (hf : Horizontal h a C K q L ψ f) (i : P.Index)

def rowAt :=
  row (s.window h a q) (base L ∘ s.inChart h a q) (s.loadAt h a b P q ψ i)

include hf in
theorem rowAt_integrals :
    SumIntegral volume (s.rowAt h a b P q L ψ i)
      (s.term h a b C P.point P.weight f.val i) ∧
    SumIntegral volume (fun y x => (‖s.rowAt h a b P q L ψ i y x‖ : ℂ))
      (s.absolute h a b C P.point P.weight f.val i) := by
  let V := (s.coordinates h a b P.point q i).sheet
  let e := s.charts b P.point i
  let D := s.pullAt h a b C K P i f
  have he := s.pullAt_eq h a b C K P q L ψ hf i
  have hc := s.loadAt_supported h a b P q ψ i
  have hs : V.domain ⊆ e.target := inter_subset_left
  have hi := (s.pullAt_integrable h a b C K P i f).mono_set hs
  have hz := s.pullAt_off h a b C K P q L ψ hf i
  change SumIntegral _ _ (∫ z in e.target,D z) ∧
    SumIntegral _ _ (↑(∫ z in e.target,‖D z‖) : ℂ)
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hs hz,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero e.open_target.measurableSet hs
      (show ∀ z ∈ e.target \ V.domain, ‖D z‖ = 0 from fun z h => (congrArg norm (hz z h)).trans norm_zero)]
  exact ⟨V.signed_area L hc hi he,V.absolute_area L hc hi he⟩

theorem rowAt_sum (y : Model p) (x : s.domain.space) :
    (∑' i, s.rowAt h a b P q L ψ i y x) =
      row (s.window h a q) (base L ∘ s.inChart h a q) (ψ ∘ s.inChart h a q) y x := by
  unfold rowAt row
  by_cases he : x ∈ s.window h a q ∧ (base L ∘ s.inChart h a q) x = y
  · simp only [ite_eq_left he]
    exact ((P.one x).smul_const (ψ (s.inChart h a q x))).tsum_eq.trans (one_smul _ _)
  · simp only [ite_eq_right he,tsum_zero]

end Param

end ANNS.ChapterIII.RegularIntegration

