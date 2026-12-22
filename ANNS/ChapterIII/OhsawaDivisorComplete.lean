module

public import ANNS.ChapterIII.OhsawaCompactHolomorphic

/-! # ANNS III.2.196. Complete Kähler metric and compactly supported forms on the complement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2330000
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

open Dolbeault
open ScalarForms (line)
open ANNS.ChapterIII.Ohsawa.Hartogs (atlas_sigma openMetric open_kahler)
local notation "ℒ₀" => ScalarForms.line (A.openAtlas (outside A D))
variable [CompactSpace X] [ConnectedSpace X]

omit [ConnectedSpace X] in
include hD in
theorem divisor_complete (kg : g.Kahler)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    ∃ m : Fundamental.Metric b₀, m.Complete ∧ m.Kahler := by
  obtain ⟨_,_,_,e⟩ := divisor_end hD h g a
  exact (openMetric g M₀).complete_of_exhaustion e.toPshExhaustion (open_kahler g kg M₀)

include hD in
theorem outside_compact_holomorphic (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) (p : ℕ) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    Subsingleton (Dolc ℒ₀ b₀ p 0) := by
  obtain ⟨m,c,_⟩ := divisor_complete hD h g kg a
  let : MeasurableSpace ↥M₀ := borel ↥M₀
  let : BorelSpace ↥M₀ := ⟨rfl⟩
  let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
  let : ConnectedSpace ↥M₀ := outside_connected hD
  let : NoncompactSpace ↥M₀ := outside_noncompact hD d
  exact compact_holomorphic_zero m c p

end ANNS.ChapterIII.Ohsawa
