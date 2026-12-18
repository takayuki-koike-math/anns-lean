module

public import Oka.PairedJumpPattern

/-! An exact weighted identity for the change of all dimensions. Each jump is charged to its two endpoints. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector
variable {v w g g' : ℕ → ℕ} {m : ℕ} (a : Pattern v w g)

def adjacent (c : ℕ → ℕ) (i : ℕ) := c i + c (i+1)

include a

theorem Pattern.balance (e : Ends v m) (c : ℕ → ℕ) :
    weighted c v = weighted c w + weighted (adjacent c) (shift g) := by
  have x := (a.bound e).1 m le_rfl
  have b := Finset.sum_range_succ' (fun i => c i * g i) m
  rw [Finset.sum_range_succ,x,a.initial,mul_zero,mul_zero,add_zero,add_zero] at b
  rw [weighted_eq c e,weighted_eq c (e.mono a.le),weighted_eq _ (a.bound e).2]
  simp only [a.eq,adjacent,shift,mul_add,add_mul,Finset.sum_add_distrib]
  rw [b]
  omega

theorem Pattern.weighted_eq_iff (e : Ends v m) (c : ℕ → ℕ) :
    weighted c w = weighted c v ↔ ∀ i, 0 < adjacent c i → g (i+1) = 0 := by
  have r : (fun _ : ℕ => 0) ≤ shift g := fun _ => Nat.zero_le _
  have z := DimensionVector.weighted_eq_iff (adjacent c) (a.bound e).2 r
  have t : weighted (adjacent c) (fun _ => 0) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i => mul_zero _
  rw [t] at z
  rw [a.balance e c]
  have y : weighted c w = weighted c w + weighted (adjacent c) (shift g) ↔
      0 = weighted (adjacent c) (shift g) := by omega
  exact y.trans (z.trans (forall_congr' fun _ => forall_congr' fun _ => eq_comm))
end Oka.Grauert.PairedJump
