module

public import ANNSUeda.PullbackEstimate

/-! # ANNS IV.8.13. Euclidean presentations on a smooth compact curve and the numerical bound (323). -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


variable [T2Space X]
open Ueda.Manuscript (surfaceCartanCore_from_anns)
variable (hs : Smooth C) (hc : IsCompact C)

include hs hc in
/-- Existence of a distance compatible with the natural unitary topology. -/
theorem hasMetric : Nonempty (Ordinary.EuclideanPicardMetric (Pic C)) := by
  let hC := hs.reduced hc.isClosed
  let _ := Ueda.Normalization.reducedCurve_locallyPathConnectedSpace C hC
  obtain ⟨T⟩ := Background.curveTriangulation_of_anns
    Background.compactRiemannTriangulable_from_anns C hC hc (hs.irreducible hc.isClosed)
  exact Ordinary.TriangulatedPicard.euclideanMetric_exists T (Pic C)
    ((Pic C).toUnitary_injective Ueda.Normalization.compactReducedNormRigidity_proved hC hc _ _ _)

def metric : Ordinary.EuclideanPicardMetric (Pic C) := (hasMetric hs hc).some

def full (d : Ordinary.EuclideanPicardMetric (Pic C)) : Ordinary.FullEuclideanCover (Pic C) d :=
  Ordinary.fullEuclideanCover_atCurve (Pic C)
    Ueda.Normalization.compactReducedNormRigidity_proved (hs.reduced hc.isClosed) hc
    (Background.unitaryPresentation_of_anns Background.compactRiemannTriangulable_from_anns
      C (hs.reduced hc.isClosed) hc (hs.irreducible hc.isClosed)) d

theorem arithmetic_iff (hu : Unitary hs hc) (d e : Ordinary.EuclideanPicardMetric (Pic C)) :
    Arithmetic hs hc hu d ↔ Arithmetic hs hc hu e :=
  (full hs hc d).metric_independent (full hs hc e) Background.flatHomExponential_proved _

/-- The rank-one specialization of (323), with the factor 2 as printed. -/
def Bound323 {G : Type} [Monoid G] [PseudoMetricSpace G] (L : G) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ n : ℕ, 1 ≤ n → (2 * (n : ℝ)) ^ (-α) ≤ dist 1 (L ^ n)

theorem Bound323.arithmetic {G : Type} [Monoid G] [PseudoMetricSpace G] {L : G}
    (h : Bound323 L) : Ordinary.IsDiophantine L := by
  obtain ⟨α,hα,hl⟩ := h
  refine ⟨2 ^ (-α),α,by positivity,hα,fun n hn => ?_⟩
  simpa only [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (Nat.cast_nonneg n)] using hl n hn

end
end ANNS.ChapterIV.SmoothCurve
