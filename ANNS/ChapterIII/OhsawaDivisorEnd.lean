module

public import ANNS.ChapterIII.OhsawaStrictEnd

/-! # ANNS III.2.196. The logarithmic exhaustion given by the canonical section. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure n} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
open ComplexGeometry.AnalyticGeometry
open Cartier Cartier.Twist
variable [T2Space X] [SecondCountableTopology X]
variable {D : Weil.Divisor A.object} (hD : Weil.Effective D)
variable (h : (divisorLine A D).data.Metric) (g : Fundamental.Metric b)
local notation "M₀" => outside A D
local notation "b₀" => Atlas.open_pure b (outside A D)

def divisorLevel := logLevel M₀ (DivisorMetric.sizeSq (divisorSection hD) h)

include g in
theorem divisor_end [CompactSpace X]
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    ∃ m : (divisorLine A D).data.Metric,
      (∀ x, (centralCurvature m b x).PosSemidef) ∧
      (∀ x : X, x ∈ Weil.support D → (centralCurvature m b x).PosDef) ∧
      StrictEnd (A.openAtlas M₀) (divisorLevel hD m) := by
  obtain ⟨m,k,p⟩ := normalize_positive (divisorLine A D) h g (divisorFrame hD)
    (section_size_smooth _ h) (fun x hx => section_size _ h (divisor_nonzero hD) x hx)
    (divisor_zero_size hD h) (fun x hx => a x (not_not.mp hx))
  exact ⟨m,k,fun x hx => p x (not_not.mpr hx),strict_log_end (divisorLine A D) m g
    (divisorFrame hD) (section_size_smooth _ m)
    (fun x hx => section_size _ m (divisor_nonzero hD) x hx)
    (divisor_zero_size hD m) k p⟩

end ANNS.ChapterIII.Ohsawa
