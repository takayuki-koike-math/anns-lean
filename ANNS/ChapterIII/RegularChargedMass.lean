module

public import ANNS.ChapterIII.RegularBallCost

/-! # ANNS III.2.96. Pointwise domination of the differentiated test form. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4870000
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

namespace Param

omit [Fintype κ] in
theorem ballCost_eq (j : ι) (z : Model p.succ) (i : κ)
    (hz : z ∈ (s.charts b t j).target)
    (hx : (s.charts b t j).symm z ∈ s.window h a Z.center) :
    s.ballCost h a t b Z B u M i j z =
      u j ((s.charts b t j).symm z) *
        (M * penalty (B.center i) (B.radius i)
          (s.inChart h a Z.center ((s.charts b t j).symm z)) *
            J ((s.coordinates h a b t Z.center j).sheet.frame z)) := by
  let Q := s.coordinates h a b t Z.center j
  have hq : z ∈ Q.sheet.domain := ⟨hz,hx⟩
  rw [ballCost,Weights.localMass,indicator_of_mem hq, Sheet.density,penalty]
  by_cases hi : s.inChart h a Z.center ((s.charts b t j).symm z) ∈ closedBall (B.center i) (2 * B.radius i)
  · have he : Q.sheet.param z ∈ s.project ⁻¹' Z.patch (B.outer i) :=
      (Z.patch_mem (B.inside i)).mpr ⟨hx,hi⟩
    rw [indicator_of_mem he,ite_eq_left hi]
    exact mul_left_comm _ _ _
  · have he : Q.sheet.param z ∉ s.project ⁻¹' Z.patch (B.outer i) :=
      fun hs => hi (Z.coord_mem (B.inside i) hs)
    rw [indicator_of_notMem he,ite_eq_right hi]
    simp only [zero_mul,mul_zero]

include hw in
theorem weighted_cost (f : Test h a C K (prior p))
    (hc : Majorant (fun j z => ∑ i, s.ballCost h a t b Z B u M i j z))
    (hf : ∀ y ∈ Z.tile, ∀ L : H p.succ →L[ℂ] H n,
        ‖localForm h a C (differential h a C K (B.trim C K f)).val Z.center y
          (fun j => L (paired p.succ j))‖ ≤ M * B.charge y * J L)
    (j : ι) (z : Model p.succ) (hz : z ∈ (s.charts b t j).target) :
    ‖weighted (s.charts b t) u (s.densities h a b C t
      (differential h a C K (B.trim C K f)).val) j z‖ ≤
        ∑ i, s.ballCost h a t b Z B u M i j z := by
  let g := (differential h a C K (B.trim C K f)).val
  by_cases hy : s.project ((s.charts b t j).symm z) ∈ Z.patch Z.tile
  · have hx : (s.charts b t j).symm z ∈ s.window h a Z.center := Z.patch_inside Subset.rfl hy
    rw [weighted,norm_smul,Real.norm_of_nonneg (hw.nonneg j _),s.eval h a b C t Z.center g j hz hx]
    refine (mul_le_mul_of_nonneg_left (hf _ (Z.coord_mem Subset.rfl hy) _) (hw.nonneg j _)).trans_eq ?_
    rw [Zone.Balls.charge,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (s.ballCost_eq h a t b Z B j z i hz hx).symm
  have he : s.densities h a b C t g j z = 0 :=
    s.density_zero h a b C g (t j) z (B.trim_off C K f hy)
  rw [weighted,he,smul_zero,norm_zero]
  exact hc.nonneg j z

end Param

end ANNS.ChapterIII.RegularIntegration




