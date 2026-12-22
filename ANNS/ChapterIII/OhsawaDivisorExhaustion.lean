module

public import ANNS.ChapterIII.OhsawaNormalizedLevel

/-! # ANNS III.2.194 and 196. The original potential at infinity and the precise lower bound. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3010000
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

open ComplexGeometry.AnalyticGeometry.Exhaustion
local notation "s₀" => DivisorMetric.sizeSq (divisorSection hD) h
variable [CompactSpace X]

include g in
theorem divisor_exhaustion
    (a : ∀ x : X, x ∈ Weil.support D → (centralCurvature h b x).PosDef) :
    ∃ φ : M₀ → ℝ, StrictEnd (A.openAtlas M₀) φ ∧ (∀ x, 1 ≤ φ x) ∧
      ∃ U : Opens X, (∀ x : X, x ∈ Weil.support D → x ∈ U) ∧
        ∀ x : M₀, x.val ∈ U → φ x = divisorLevel hD h x := by
  have j (x : X) (hx : x ∈ M₀) : 0 < s₀ x := by
    rw [section_size _ h (divisor_nonzero hD) _ hx]
    exact size_pos _ h _ hx
  have c : Continuous s₀ :=
    continuous_iff_continuousAt.mpr fun x => (section_size_smooth _ h x trivial).continuousAt
  have hn (x : X) : 0 ≤ s₀ x := by
    by_cases hx : x ∈ M₀
    · exact (j x hx).le
    exact (divisor_zero_size hD h x hx).ge
  obtain ⟨t,ht,u⟩ := positive_near (divisorLine A D) h g c hn
    (fun x hx => a x (Classical.byContradiction fun he => (j x he).ne' hx))
  let m := min t 1
  have hm : 0 < m := lt_min ht one_pos
  exact ⟨normalizedLevel hD h m,
    normalized_end_aux hD h g m hm (fun x hx => u x (hx.trans (min_le_left _ _))),
    fun _ => normalizedLog_lower hm (min_le_right _ _) _,normalized_near hD h m⟩

end ANNS.ChapterIII.Ohsawa
