module

public import ANNS.ChapterIII.GradientGraphTheorem

/-! # Convergence of a local descent with a summable displacement budget -/

@[expose] public section
noncomputable section

set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000
set_option maxRecDepth 4300
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open Set Filter Function Metric Topology TopologicalSpace
open scoped Classical Topology ContDiff NNReal
namespace ANNS.ChapterIII.Descent

variable {X : Type} [MetricSpace X] {a : X} {U : Set X} {ρ : X → ℝ} {T : X → X}

/-- Conditions only on U. The vanishing set of ρ will receive a local retraction. -/
structure Control (a : X) (U : Set X) (ρ : X → ℝ) (T : X → X) : Prop where
  zero : ρ a = 0
  cont : ∀ x ∈ U,ContinuousAt ρ x
  step : ∀ x ∈ U,ContinuousAt T x
  pos : ∀ x,0 ≤ ρ x
  drop : ∀ x ∈ U,dist (T x) x + ρ (T x) ≤ ρ x
  fixed : ∀ x ∈ U,T x = x ↔ ρ x = 0

def basin (a : X) (ρ : X → ℝ) (r : ℝ) := {x | dist x a + ρ x < r}

namespace Control
variable {r : ℝ} (h : Control a U ρ T) (hr : closedBall a r ⊆ U)
include h hr

theorem iterate {x : X} (hx : x ∈ U) (hb : x ∈ basin a ρ r) (n : ℕ) :
    T^[n] x ∈ U ∧ T^[n] x ∈ basin a ρ r := by
  induction n with
  | zero => exact ⟨hx,hb⟩
  | succ n ih =>
    rw [iterate_succ_apply']
    let y := T^[n] x
    have hd := h.drop y ih.1
    have he : dist y a + ρ y < r := ih.2
    have hi : T y ∈ U := hr (show dist (T y) a ≤ r from by
      have hl := dist_triangle (T y) y a
      linarith [h.pos (T y)])
    exact ⟨hi,show dist (T y) a + ρ (T y) < r from by
      linarith [dist_triangle (T y) y a]⟩

theorem dist_iterates {x : X} (hx : x ∈ U) (hb : x ∈ basin a ρ r)
    {m n : ℕ} (hmn : m ≤ n) :
    dist (T^[n] x) (T^[m] x) + ρ (T^[n] x) ≤ ρ (T^[m] x) := by
  induction n,hmn using Nat.le_induction with
  | base => simp
  | succ n _ ih =>
    rw [iterate_succ_apply']
    linarith [dist_triangle (T (T^[n] x)) (T^[n] x) (T^[m] x),
      h.drop _ (h.iterate hr hx hb n).1]

end Control

end ANNS.ChapterIII.Descent
