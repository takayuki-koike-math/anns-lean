module

public import ANNS.ChapterIII.NadelTranslatedData
public import ANNS.ChapterIII.MultiplierVolume

/-! # ANNS III.2.134. Nadel coherence on a ball, with no analytic or metric existence hypotheses -/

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

variable [T2Space X] [SecondCountableTopology X] {s : ℝ} {u : X → WithBot ℝ}

include hd hs hu hc hne hr ht hR in
theorem theorem_2_134_ball (hdisk : d.target = region p s)
    (h : A.PshOn u univ) (he : ∀ y,u y = w (d y)) :
    (pshIdeal (dV g) h).IsCoherent := by
  let G := euclideanMetric hd hs b
  have hm : pshIdeal (dV g) h = pshIdeal (dV G) h :=
    independent g G (psh_admissible _ h) (psh_admissible _ h)
  rw [hm]
  obtain ⟨k,hk,hk'⟩ := complete_on_chart hd hs b hdisk
  have ha : BallData k G (extended ∘ u) :=
    ball_data hd hs k hu hc hne hr ht hR (fun y ↦ congrArg extended (he y))
  exact (theorem_2_134_chart k G hk hk' (coordinate_exhaustion hd hs hdisk) h ha).2

end Multiplier

end ANNS.ChapterIII.ComplexGeometry
