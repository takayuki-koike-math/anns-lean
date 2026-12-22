module

public import ANNS.ChapterIII.OhsawaDivisorExhaustion
public import ANNS.ChapterIII.OhsawaCompactLefschetz

/-! # ANNS III.2.196. The two vanishings on the complement and the Lefschetz map. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2880000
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

include hD in
theorem outside_top_zero (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef)
    (e : q+1 ≤ n) : Subsingleton (Dol ℒ₀ n (q+1)) := by
  obtain ⟨_,s,_⟩ := divisor_exhaustion hD h g a
  let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
  let : ConnectedSpace ↥M₀ := outside_connected hD
  let : NoncompactSpace ↥M₀ := outside_noncompact hD d
  exact s.vanish (openMetric g M₀) (open_kahler g kg M₀) e

include hD in
theorem outside_lefschetz (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef)
    (e : n = p+1) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    Bijective (compactLefschetz (openMetric g M₀) (open_kahler g kg M₀) p) := by
  let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
  have : Subsingleton (Dol ℒ₀ (p+1) 1) := by
    rw [← e]
    exact outside_top_zero hD h g kg d a (by omega)
  have : Subsingleton (Dolc ℒ₀ b₀ p 0) := outside_compact_holomorphic hD h g kg d a p
  exact compactLefschetz_bijective _ _ _

end ANNS.ChapterIII.Ohsawa

