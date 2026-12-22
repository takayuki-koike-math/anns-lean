module

public import ANNS.ChapterIII.OhsawaOutsideTop

/-! # ANNS III.2.196. The precise exhaustion, the Lefschetz isomorphism and both zero groups on the complement. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3430000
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

def lefschetz_2_196 (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    Dolc ℒ₀ b₀ 1 0 ≃ₗ[ℂ] Dol ℒ₀ 2 1 := by
  let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
  exact LinearEquiv.ofBijective (compactLefschetz g₀ (open_kahler g kg M₀) 1)
    (outside_lefschetz hD h g kg d a rfl)

theorem lefschetz_2_196_apply (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    ∀ v : Dolc ℒ₀ b₀ 1 0, lefschetz_2_196 hD h g kg d a v =
      compactLefschetz g₀ (open_kahler g kg M₀) 1 v := by
  intro _ _
  rfl

theorem remark_2_196 (kg : g.Kahler) (d : D ≠ 0)
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
    (∃ φ : M₀ → ℝ, StrictEnd (A.openAtlas M₀) φ ∧ (∀ x, 1 ≤ φ x) ∧
      ∃ U : Opens X, (∀ x : X, x ∈ Weil.support D → x ∈ U) ∧
        ∀ x : M₀, x.val ∈ U → φ x = divisorLevel hD h x) ∧
    Subsingleton (Dolc ℒ₀ b₀ 1 0) ∧
    Bijective (compactLefschetz g₀ (open_kahler g kg M₀) 1) ∧
    Subsingleton (Dol ℒ₀ 2 1) := by
  let : SigmaCompactSpace ↥M₀ := atlas_sigma b₀
  exact ⟨divisor_exhaustion hD h g a,outside_compact_holomorphic hD h g kg d a 1,
    outside_lefschetz hD h g kg d a rfl,outside_top_zero hD h g kg d a (by decide)⟩

end ANNS.ChapterIII.Ohsawa
