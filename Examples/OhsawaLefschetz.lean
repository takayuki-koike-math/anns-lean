import ANNS.ChapterIII.OhsawaLefschetz

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.Ohsawa
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {p q r : ℕ}
open KodairaEmbedding Plurisubharmonic Plurisubharmonic.Strict
variable {b : A.Pure 2} {ψ : X → ℝ} {c : ℝ} {K : Set X} {W U : Opens X}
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

local notation "g₀" => openMetric g (outside A D)

include hD in
example (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    Subsingleton (Dol ℒ₀ 2 1) :=
  (remark_2_196 hD h g kg d a).2.2.2

include hD in
example (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    Dolc ℒ₀ b₀ 1 0 ≃ₗ[ℂ] Dol ℒ₀ 2 1 :=
  lefschetz_2_196 hD h g kg d a

include hD in
example (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    Bijective (compactLefschetz g₀ (open_kahler g kg M₀) 1) :=
  (remark_2_196 hD h g kg d a).2.2.1

omit [ConnectedSpace X] in
example (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    ∃ φ : M₀ → ℝ, StrictEnd (A.openAtlas M₀) φ ∧ (∀ x, 1 ≤ φ x) ∧
      ∃ U : Opens X, (∀ x : X, x ∈ Weil.support D → x ∈ U) ∧
        ∀ x : M₀, x.val ∈ U → φ x = divisorLevel hD h x :=
  divisor_exhaustion hD h g a

end ANNS.ChapterIII.Ohsawa
