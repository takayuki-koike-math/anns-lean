module

public import ANNS.ChapterIII.RegularComplexCharts

/-! # ANNS III.2.96. Positive determinant on the overlap of two parametrizations from different resolutions -/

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

variable (u : Source R A) (c : u.smooth.chart.atlas.Pure p)
    [Nonempty (regularPart R A)]

variable (x : s.domain.space) (y : u.domain.space) {z : Model p}

theorem swap_differentiable (hz : z ∈ (s.swap b u c x y).source) :
    DifferentiableAt ℝ (s.swap b u c x y) z := by
  have hd := (s.swap_analytic b u c x y _ (s.swap_source b u c x y hz)).differentiableAt
  rw [s.swap_eq b u c x y]
  exact (Atlas.Paired.join p).symm.differentiableAt.comp z
    ((hd.restrictScalars ℝ).comp z (Atlas.Paired.join p).differentiableAt)

theorem swap_positive (hz : z ∈ (s.swap b u c x y).source) :
    0 < (fderiv ℝ (s.swap b u c x y) z).det := by
  have hm := s.swap_source b u c x y hz
  have hf := s.swap_biholomorphic b u c x y
  have hd := (hf.forward _ hm).differentiableAt
  have hp := Jacobian.positive_det hd (hf.det_ne hm)
  let e := Atlas.Paired.join p
  have hd' := (hd.restrictScalars ℝ).hasFDerivAt
  have hc := e.symm.hasFDerivAt.comp z (hd'.comp z e.hasFDerivAt)
  rw [s.swap_eq b u c x y,hc.fderiv]
  exact hp.trans_eq (LinearMap.det_conj
    (fderiv ℝ (s.swapC b u c x y) (e z)).toLinearMap e.symm.toLinearEquiv).symm

theorem swap_commutes (hz : z ∈ (s.swap b u c x y).source) :
    s.project ((coord b x).symm z) =
      u.project ((coord c y).symm (s.swap b u c x y z)) := by
  rw [← s.param_image b x hz.1, ← u.param_image c y ((s.swap b u c x y).map_source hz).1]
  exact congrArg Subtype.val ((u.param c y).left_inv hz.2).symm

end Source

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
