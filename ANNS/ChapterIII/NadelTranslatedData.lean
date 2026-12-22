module

public import ANNS.ChapterIII.NadelTranslatedMetric
public import ANNS.ChapterIII.NadelBallMetric

/-! # ANNS III.2.134. Construct all of the ball data from a psh weight on a larger domain -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set MeasureTheory
open WeightedIntegral
open scoped Topology Classical ENNReal

namespace Multiplier

open PointBlowup Hardy ComplexTangent HodgeVolume
open scoped ContDiff NNReal
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x : X} {n k : ℕ}
    (c : Center A x n)


open Atlas Atlas.Pure Plurisubharmonic
open _root_.Metric
variable {d : OpenPartialHomeomorph X (H (n+1))}
    (hd : A.Admits ⟨n+1,d⟩) (hs : ∀ y,y ∈ d.source)
    {Ω : Opens (H (n+1))} {p : H (n+1)} {r R : ℝ} {w : H (n+1) → WithBot ℝ}

open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open AnalyticGeometry.Exhaustion
variable {b : A.Pure (n+1)} (g : Fundamental.Metric b)
    [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] {φ : X → EReal}
    (hu : Psh Ω w) (hc : _root_.IsPreconnected (Ω : Set (H (n+1)))) (hne : ∃ z ∈ Ω,w z ≠ ⊥)
    (hr : r < R) (ht : d.target ⊆ ball p r) (hR : closedBall p R ⊆ Ω)

omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] in
theorem determinant_one (b : A.Pure (n+1)) (x y : X) :
    detIn (euclideanMetric hd hs b)
      (centeredDisplay (recenter hd hs x) (recenter_source hd hs x) (unitFrame A)) y = 1 := by
  change (baseEntries (euclideanMetric hd hs b) (recenter hd hs x).e ((recenter hd hs x).e y)).det.re = 1
  rw [recenter_base,baseEntries_eq]
  change (b.matrixIn (Fundamental.Metric.globalLevi b (Strict.square ∘ d)) d (d y)).det.re = 1
  rw [square_in_chart hd hs b (d.map_source (hs y)),Matrix.det_one,Complex.one_re]

include hu hc hne hr ht hR in
theorem ball_data (he : ∀ y, φ y = extended (w (d y))) :
    BallData g (euclideanMetric hd hs b) φ := by
  intro x
  refine ⟨recenter hd hs x,recenter_source hd hs x,
    bounded_chart _ (recenter_target hd hs ht x),⟨1,fun y ↦ (determinant_one hd hs b x y).le⟩,?_⟩
  apply pole_data_psh _ _ _ _ _ (shift_psh hu (d x)) (shift_connected hc (d x))
    (shift_finite hne (d x)) _ hr (recenter_target hd hs ht x) (shift_inside hR (d x))
  intro y
  change φ y = extended (w (d y - d x + d x))
  rw [sub_add_cancel,he]

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
