module

public import ANNS.ChapterIII.SumIntegral
public import ANNS.ChapterIII.IntegrationCharacterization
public import ANNS.ChapterIII.IntegrationMeasures
public import ANNS.ChapterIII.HolomorphicJacobian

/-! # ANNS III.2.99. Normalized projection tests and the real Jacobian in paired coordinates -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

namespace Source
open Atlas.Paired MeasureTheory Bundle ManifoldPullback OrientedAtlasIntegral

variable (s : Source R A) (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (b : s.smooth.chart.atlas.Pure p)

open ManifoldSimplexCurrents ManifoldExteriorDerivative

variable (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Bidegree

def horizontal (L : H n →L[ℂ] H p) : Frame.Alt n (p*2) :=
  ((2:ℂ)^p)⁻¹ • Frame.realize (p*2) (Bidegree.test (LinearMap.toMatrix' L.toLinearMap))

def base (L : H n →L[ℂ] H p) : H n →L[ℝ] Model p :=
  (Atlas.Paired.join p).symm.toContinuousLinearMap.comp (L.restrictScalars ℝ)

theorem horizontal_eval (L : H n →L[ℂ] H p) (M : H p →L[ℂ] H n) :
    horizontal L (fun i ↦ M (Frame.paired p i)) =
      (Complex.normSq (LinearMap.det (L.comp M).toLinearMap) : ℂ) := by
  rw [horizontal,ContinuousAlternatingMap.smul_apply,Frame.test_value,smul_eq_mul,
    inv_mul_cancel_left₀ (by simp),← LinearMap.toMatrix'_comp,LinearMap.det_toMatrix']
  rfl

theorem base_jac (L : H n →L[ℂ] H p) {G : H p → H n} {z : Model p}
    (hg : DifferentiableAt ℂ G (Atlas.Paired.join p z)) :
    (fderiv ℝ (base L ∘ G ∘ Atlas.Paired.join p) z).det =
    Complex.normSq (LinearMap.det (L.comp (fderiv ℂ G (Atlas.Paired.join p z))).toLinearMap) := by
  let e := Atlas.Paired.join p
  let M := fderiv ℂ G (e z)
  have hc := e.symm.hasFDerivAt.comp z
    (((L.hasFDerivAt.comp _ hg.hasFDerivAt).restrictScalars ℝ).comp z e.hasFDerivAt)
  change (fderiv ℝ (e.symm ∘ (L ∘ G) ∘ e) z).det = _
  rw [hc.fderiv]
  refine (LinearMap.det_conj ((L.comp M).toLinearMap.restrictScalars ℝ)
    e.symm.toLinearEquiv).trans ?_
  rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply]

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
