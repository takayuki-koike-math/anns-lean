module

public import ANNSUedaBridge.HermanTempered

/-! # ANNS III.3.11. Rounding exponentials to integer partial quotients. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}

theorem ceil_log (h : 0 ≤ x) :
    x ≤ Real.log (⌈Real.exp x⌉₊:ℝ) ∧ Real.log ((⌈Real.exp x⌉₊:ℝ)+1) ≤ x+2 := by
  have t : 1 ≤ Real.exp x := Real.one_le_exp h
  constructor
  · rw [← Real.exp_le_exp,Real.exp_log ((zero_lt_one.trans_le t).trans_le (Nat.le_ceil _))]
    exact Nat.le_ceil _
  rw [Real.log_le_iff_le_exp (by positivity),Real.exp_add]
  have b := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 2) (Real.exp_pos x).le
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le]

theorem Entries.exponential (e : Entries θ a) (n : ℕ)
    (p : a n = ⌈Real.exp x⌉₊) (h : 0 ≤ x) :
    x < cost θ n ∧ cost θ n ≤ x+2 := by
  have u := e.log_lower n
  have v := e.log_upper n
  rw [p] at u v
  exact ⟨(ceil_log h).1.trans_lt u,v.le.trans (ceil_log h).2⟩

def rapid : ℕ → ℕ
  | 0 => 2
  | n+1 => ⌈Real.exp (rapid n)⌉₊

theorem rapid_pos (n : ℕ) : 1 ≤ rapid n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [rapid]
    exact Nat.ceil_pos.mpr (Real.exp_pos _)

end Herman
end
end ANNS.ChapterIII.Dynamics
