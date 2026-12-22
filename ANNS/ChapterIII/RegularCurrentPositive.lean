module

public import ANNS.ChapterIII.RegularCurrentType

/-! # ANNS III.2.96. Semipositivity and smooth scalar multiplication on the regular part. -/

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

theorem current_nonnegative (f : Test h a C K (p * 2))
    (hf : ∀ x,∀ L : H p →L[ℂ] H n,0 ≤ atPoint h a C f.val x (fun i ↦ L (Frame.paired p i))) :
    0 ≤ s.current h a b C K ha hp f := by
  let P := s.division b
  rw [s.current_sum h a b C K ha hp P f]
  apply tsum_nonneg
  intro i
  unfold chartIntegral
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (coord b (P.point i)).open_target.measurableSet] with z hz
  obtain ⟨L,he⟩ := s.density_frame h a b C f.val (P.point i) z hz
  rw [he,Complex.real_smul]
  exact mul_nonneg ((Positivity.nonneg_iff_coeff _).mpr ⟨_,P.weights.nonneg i _,rfl⟩) (hf _ L)

theorem current_positive : PositiveCurrent h a C K p (s.current h a b C K ha hp) := by
  intro f hf
  apply s.current_nonnegative h a b C K ha hp f
  intro x L
  obtain ⟨v,hv,he⟩ := hf x
  rw [he]
  exact Frame.strong_nonneg L hv

theorem current_weak (hle : p ≤ n) (f : Test h a C K (p * 2)) (hf : Weak h a C p f.val) :
    0 ≤ s.current h a b C K ha hp f := by
  apply s.current_nonnegative h a b C K ha hp f
  intro x L
  obtain ⟨v,hv,hw,he⟩ := hf x
  rw [he]
  exact Frame.semipositive hle L hv hw

variable {φ : R.space → ℂ} (hφ : SmoothScalar h a φ) (f : Test h a C K (p * 2))

theorem density_mul (y : s.domain.space) (z : Model p) :
    s.density h a b C (mulTest h a C K hφ f).val y z =
      φ (s.project ((coord b y).symm z)) * s.density h a b C f.val y z := by
  let := h.hausdorff
  let := a.charted
  let := a.real ∞
  let := s.smooth.hausdorff
  let := s.sigma b
  let := charted b
  let := Atlas.Paired.smooth b ∞
  unfold density coefficient ManifoldPullback.form scalarForm mulTest
  rw [SmoothBundle.CoordinateCover.testMultiply_glue,map_smul]
  rfl

end Param

end ANNS.ChapterIII.RegularIntegration
