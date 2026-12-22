module

public import ANNS.ChapterIII.OhsawaInterior

/-! # ANNS III.2.194. A single constant on compact subsets, uniform over the full family of forms. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2940000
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
open Metric Positivity
open scoped ENNReal
open DisplayProbe
local notation "I₀" => HolBundle.Line.trivial A
variable {a : OpenPartialHomeomorph X (H n)} (ha : A.Admits ⟨n,a⟩)
    (g : Fundamental.Metric b) (v : Tests (HolBundle.Line.trivial A).data n 0)
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]

theorem compact_bound (k : IsCompact K) (i : K ⊆ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ K, ∀ v : Tests (I₀).data n 0, closedOn W v →
      normSq g (unitMetric A) v x ≤ C * squareIntegral g W v := by
  let R (T : Set X) := ∃ C : ℝ, 0 < C ∧ ∀ x ∈ T, ∀ v : Tests (I₀).data n 0, closedOn W v →
      normSq g (unitMetric A) v x ≤ C * squareIntegral g W v
  refine k.induction_on (p:=R) ⟨1,one_pos,by simp⟩ ?_ ?_ ?_
  · rintro V T e ⟨C,hC,h⟩
    exact ⟨C,hC,fun x hx => h x (e hx)⟩
  · rintro V T ⟨C,hC,h⟩ ⟨D,hD,h'⟩
    refine ⟨max C D,lt_max_of_lt_left hC,?_⟩
    intro x hx v ev
    rcases hx with hx|hx
    · exact (h x hx v ev).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (squareIntegral_nonneg g v W))
    exact (h' x hx v ev).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (squareIntegral_nonneg g v W))
  intro x hx
  obtain ⟨C,hC,t⟩ := chart_local (b.admitted x) g (b.mem x) (i hx)
  exact ⟨_,mem_nhdsWithin_of_mem_nhds t,C,hC,fun _ hy => hy⟩

theorem uniform_small (k : IsCompact K) (i : K ⊆ W) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v : Tests (I₀).data n 0, closedOn W v →
      squareIntegral g W v < δ → ∀ x ∈ K, normSq g (unitMetric A) v x < ε := by
  obtain ⟨C,hC,t⟩ := compact_bound g k i
  refine ⟨ε / C,div_pos hε hC,fun v hv e x hx => (t x hx v hv).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hC).mp e

end ANNS.ChapterIII.Ohsawa
