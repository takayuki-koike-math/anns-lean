module

public import Oka.PairedJumpBalance

/-! Both parity sums increase by the same amount and any change increases each sum strictly. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.PairedJump
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan _root_.Oka.Grauert.Perfect DimensionVector
variable {v w g g' : ℕ → ℕ} {m : ℕ} (a : Pattern v w g)

def even (i : ℕ) : ℕ := if i % 2 = 0 then 1 else 0
def odd (i : ℕ) : ℕ := if i % 2 = 0 then 0 else 1

theorem adjacent_even : adjacent even = fun _ => 1 := by
  funext i
  unfold adjacent even
  split_ifs <;> omega

theorem adjacent_odd : adjacent odd = fun _ => 1 := by
  funext i
  unfold adjacent odd
  split_ifs <;> omega

def size (g : ℕ → ℕ) := weighted (fun _ => 1) (shift g)

theorem sum_parity (e : Ends v m) :
    weighted (fun _ => 1) v = weighted even v + weighted odd v := by
  rw [weighted_eq _ e,weighted_eq _ e,weighted_eq _ e,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold even odd
  split_ifs <;> simp

include a

theorem Pattern.parity (e : Ends v m) :
    weighted even v = weighted even w + size g ∧
      weighted odd v = weighted odd w + size g ∧
      weighted (fun _ => 1) v = weighted (fun _ => 1) w + 2 * size g := by
  have u := a.balance e even
  have z := a.balance e odd
  rw [adjacent_even] at u
  rw [adjacent_odd] at z
  refine ⟨u,z,?_⟩
  rw [sum_parity e,sum_parity (e.mono a.le),u,z]
  unfold size
  omega

theorem Pattern.strict (e : Ends v m) (l : w ≠ v) (c : ℕ → ℕ) (k : ∀ i, 0 < adjacent c i) :
    weighted c w < weighted c v := by
  refine lt_of_le_of_ne (weighted_le c e a.le) fun z => l (a.eq_iff.mpr fun i => ?_)
  exact (a.weighted_eq_iff e c).mp z i (k i)

theorem Pattern.size_pos (e : Ends v m) (l : w ≠ v) : 0 < size g := by
  have r := a.strict e l even (by rw [adjacent_even]; exact fun _ => Nat.one_pos)
  rw [(a.parity e).1] at r
  omega
end Oka.Grauert.PairedJump
