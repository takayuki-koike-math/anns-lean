module

public import ANNS.ChapterIII.RegularProductCutoff
public import ANNS.ChapterIII.RegularStokesAway

/-! # ANNS III.2.96. A smooth function equal to one on all the inner balls. -/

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
variable {h a} {Z : Zone h a A p} [Fintype ι] (B : Z.Balls ι)

namespace Zone.Balls

def factor (i : ι) : H n → ℂ := screen (B.center i) (B.radius i)

def mask (y : H n) := 1 - (∏ i, B.factor i) y

def charge (y : H n) := ∑ i, penalty (B.center i) (B.radius i) y

theorem mask_smooth : ContDiff ℝ ∞ B.mask :=
  contDiff_const.sub (contDiff_prod' (fun _ _ => screen_smooth))

theorem mask_one {i : ι} {y : H n} (hy : y ∈ B.inner i) : B.mask y = 1 := by
  rw [mask,Finset.prod_apply,Finset.prod_eq_zero (Finset.mem_univ i)
    (show B.factor i y = 0 from screen_zero (B.pos i) hy),sub_zero]

theorem mask_zero {y : H n} (hy : y ∉ Z.tile) : B.mask y = 0 := by
  rw [mask,Finset.prod_apply,Finset.prod_eq_one,sub_self]
  exact fun i _ => (screen_one (B.pos i) (fun hz => hy (B.inside i hz))).eq_of_nhds

theorem charge_nonneg (y : H n) : 0 ≤ B.charge y :=
  Finset.sum_nonneg fun i _ => penalty_nonneg (B.pos i) _ _

theorem mask_bound {M : ℝ} (hm : 0 ≤ M)
    (hf : ∀ y : H n, ‖fderiv ℝ outsideUnit y‖ ≤ M) (y : H n) :
    ‖B.mask y‖ + ‖fderiv ℝ B.mask y‖ ≤ (2+M) * B.charge y := by
  unfold mask charge
  rw [fderiv_const_sub,norm_neg,Finset.mul_sum]
  exact (product_bound B.factor y (fun _ => screen_smooth)
    (fun _ => screen_norm _ _ _) Finset.univ).trans
      (Finset.sum_le_sum fun i _ => penalty_bound hm hf (B.pos i) (B.small i) _ _)

end Zone.Balls

end ANNS.ChapterIII.RegularIntegration
