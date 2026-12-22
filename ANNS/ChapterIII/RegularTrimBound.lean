module

public import ANNS.ChapterIII.RegularMaskDifferential
public import ANNS.ChapterIII.RegularExteriorBound

/-! # ANNS III.2.96. Uniform cost of differentiating a test form near finitely many balls. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4050000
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

namespace Zone

variable {h a} (Z : Zone h a A p)

theorem trim_bound (f : Test h a C K k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ι : Type) [Fintype ι] (B : Z.Balls ι), ∀ z ∈ Z.tile,
      ‖localForm h a C (differential h a C K (B.trim C K f)).val Z.center z‖ ≤
        M * B.charge z := by
  obtain ⟨u,hu,he⟩ := exterior_bound (a.coord Z.center).open_target
    (Source.local_smooth h a C f.val Z.center) Z.compact Z.inside
  obtain ⟨v,hv,hd⟩ := outside_derivative n
  refine ⟨u * (2+v),by positivity,fun ι _ B z hz => ?_⟩
  rw [B.trim_coord C K f (Z.inside hz),mul_assoc]
  exact (he _ B.mask_smooth z hz).trans (mul_le_mul_of_nonneg_left (B.mask_bound hv hd z) hu)

variable (Z : Zone h a A p.succ)

theorem trim_frame (f : Test h a C K (prior p)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (ι : Type) [Fintype ι] (B : Z.Balls ι), ∀ z ∈ Z.tile,
      ∀ L : H p.succ →L[ℂ] H n,
        ‖localForm h a C (differential h a C K (B.trim C K f)).val Z.center z
          (fun j => L (paired p.succ j))‖ ≤ M * B.charge z * J L := by
  obtain ⟨u,hu,he⟩ := Z.trim_bound C K f
  obtain ⟨v,hv,hd⟩ := gram_op n p.succ
  refine ⟨v*u,mul_nonneg hv hu,fun ι _ B z hz L => ?_⟩
  rw [mul_assoc v]
  exact (hd _ L).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (he ι B z hz) hv) (J_nonneg _))

end Zone

end ANNS.ChapterIII.RegularIntegration
