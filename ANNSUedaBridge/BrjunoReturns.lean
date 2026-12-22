module

public import ANNSUedaBridge.BrjunoPartition

/-! # ANNS III.3.12. Sequences of scales and the series (255) -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Brjuno
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


variable {Q : ℕ → ℝ}


/-- A sequence of return scales. Monotonicity is not needed here. -/
structure Returns (e Q : ℕ → ℝ) : Prop where
  start : Q 0 = 1
  one : ∀ i, 1 ≤ Q i
  scale : ∀ i, Scale e (Q i)
  unbounded : ∀ n : ℕ, ∃ N : ℕ, 2*(n:ℝ) ≤ Q N

def weight (Q : ℕ → ℝ) (i : ℕ) : ℝ := Real.log (Q (i+1)) / Q i

/-- This is (255), with the one harmless summand at index zero. -/
def Condition (Q : ℕ → ℝ) : Prop := Summable (weight Q)

theorem condition_iff (Q : ℕ → ℝ) :
    Condition Q ↔ Summable (fun n : ℕ => Real.log (Q (n+2)) / Q (n+1)) :=
  (summable_nat_add_iff 1 (f:=weight Q)).symm

theorem Returns.pos (h : Returns e Q) (i : ℕ) : 0 < Q i := (h.scale i).pos

theorem Returns.divisor (h : Returns e Q) (n : ℕ) (hn : 0 < n) : 0 < e n := by
  obtain ⟨i,t⟩ := h.unbounded n
  exact (div_pos (by norm_num : (0:ℝ) < 2) (h.pos i)).trans_le ((h.scale i).small n hn t)

theorem Returns.weight_nonneg (h : Returns e Q) (i : ℕ) : 0 ≤ weight Q i :=
  div_nonneg (Real.log_nonneg (h.one _)) (h.pos _).le

theorem Returns.threshold (h : Returns e Q) (hn : 2 ≤ n) (w : 2*(n:ℝ) ≤ Q N) :
    1 / Q N ≤ e (n-1) := by
  apply (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (h.pos N).le).trans
  apply (h.scale N).small _ (by omega)
  rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  linarith

end Brjuno

end
end ANNS.ChapterIII.Dynamics
