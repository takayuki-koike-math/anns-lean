module

public import ANNS.ChapterIII.RegularTrimBound
public import ANNS.ChapterIII.RegularMajorantSum

/-! # ANNS III.2.96. A summable majorant with the codimension-one radius exponent. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3850000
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
variable (b : s.smooth.chart.atlas.Pure p.succ) (hp : ∀ z, localDim (subspace R A) z = p.succ)
  {κ : Type} [Fintype κ] (Z : Zone h a A p.succ) (B : Z.Balls κ)
  {M : ℝ} (hw : Weights (s.charts b t) u)

theorem radius_cost {r : ℝ} (hr : 0 < r) (M c : ℝ) (p : ℕ) :
    M * r⁻¹ * (c * (2*r)^(p.succ*2)) =
      (M*c*2^(p.succ*2)) * r^(p*2+1) := by
  rw [mul_pow,show p.succ * 2 = (p*2+1)+1 by omega, pow_succ r]
  field_simp

namespace Param

def ballCost (u : ι → s.domain.space → ℝ) (M : ℝ) (i : κ) (j : ι) (z : Model p.succ) :=
  (M * (B.radius i)⁻¹) * Weights.localMass (s.coordinates h a b t Z.center) u
    (s.project ⁻¹' Z.patch (B.outer i)) j z

omit [Fintype κ] in
include ha hw in
theorem ballCost_bound (hm : 0 ≤ M) (i : κ) :
    Majorant (s.ballCost h a t b Z B u M i) ∧
    Majorant.total (s.ballCost h a t b Z B u M i) ≤
      (M*Z.control.rate*2^(p.succ*2)) * B.radius i ^ (p*2+1) := by
  have hr := B.pos i
  obtain ⟨hd,he⟩ := hw.local_majorant (s.coordinates h a b t Z.center) Z.control
    (s.injective_chart h a Z.center)
    ((Z.patch_closed (isCompact_closedBall _ _) (B.inside i)).preimage s.continuous)
    (Z.subset_window s (B.inside i)) (Z.maps s ha (B.inside i)) (by positivity)
  have hh := mul_nonneg hm (inv_nonneg.mpr hr.le)
  refine ⟨hd.scale hh,?_⟩
  unfold ballCost
  rw [Majorant.total_scale,← radius_cost hr]
  exact mul_le_mul_of_nonneg_left he hh

include ha hw in
theorem totalCost_bound (hm : 0 ≤ M) :
    Majorant (fun j z => ∑ i, s.ballCost h a t b Z B u M i j z) ∧
      Majorant.total (fun j z => ∑ i, s.ballCost h a t b Z B u M i j z) ≤
        (M*Z.control.rate*2^(p.succ*2)) * ∑ i, B.radius i ^ (p*2+1) := by
  have hf := s.ballCost_bound h a t ha b Z B hw hm
  obtain ⟨hg,he⟩ := Majorant.finset _ (fun i => (hf i).1) Finset.univ
  refine ⟨hg,?_⟩
  rw [he,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => (hf i).2

end Param

end ANNS.ChapterIII.RegularIntegration

