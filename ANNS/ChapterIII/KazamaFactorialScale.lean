module

public import ANNS.ChapterIII.KazamaArithmetic
public import ANNS.ChapterI.LiouvilleNumbers
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

/-! # ANNS III.2.202. A factorial scale with an exponential upper bound -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Factorial

open Set Filter Function Metric ANNS
open scoped Topology Real
variable {u z : ℂ} {θ : ℝ} {n : ℕ}
open LiouvilleNumber
open scoped Nat
variable {k q : ℕ}

theorem two_steps (k : ℕ) : (k+2)! ≤ 8 * 10 ^ k ! := by
  have h : k + 2 ≤ 2 ^ (k ! + 1) := by
    have a := Nat.self_le_factorial k
    have b := Nat.lt_two_pow_self (n:= k ! + 1)
    omega
  calc
    (k+2)! = (k+2)*((k+1)*k !) := by rw [Nat.factorial_succ,Nat.factorial_succ]
    _ ≤ 2 ^ (k ! + 1) * (2 ^ (k ! + 1) * 2 ^ (k ! + 1)) := by
      exact Nat.mul_le_mul h (Nat.mul_le_mul (by omega)
        (le_trans (by omega : k ! ≤ k ! + 1) Nat.lt_two_pow_self.le))
    _ = 8 * (2 ^ 3) ^ k ! := by
      rw [pow_succ,pow_right_comm 2 3]
      ring
    _ ≤ 8 * 10 ^ k ! := Nat.mul_le_mul_left _ (pow_le_pow_left₀ (by decide) (by decide) _)

theorem select_scale (hq : 0 < q) :
    ∃ k : ℕ, 3 ≤ k ∧ q < 10 ^ k ! ∧ (k+1)! ≤ 24*q := by
  have e : ∃ j : ℕ, q < 10 ^ (j+3)! := by
    refine ⟨q,lt_of_lt_of_le (Nat.lt_two_pow_self (n:=q)) ?_⟩
    exact (pow_le_pow_left₀ (by decide : 0 ≤ (2:ℕ)) (by decide : (2:ℕ) ≤ 10) q).trans
      (pow_le_pow_right₀ (by decide) (le_trans (by omega) (Nat.self_le_factorial _)))
  refine ⟨Nat.find e + 3,by omega,Nat.find_spec e,?_⟩
  generalize he : Nat.find e = j
  cases j with
  | zero =>
    change 24 ≤ 24*q
    omega
  | succ j =>
    have h : 10 ^ (j+3)! ≤ q := le_of_not_gt (Nat.find_min e (m:=j) (by omega))
    exact (two_steps (j+3)).trans (by omega)

abbrev denom (k : ℕ) : ℝ := 10 ^ (k !)

theorem denom_large (k : ℕ) : 2 ≤ denom k := by
  have t : (10:ℝ)^1 ≤ denom k := pow_le_pow_right₀ (by norm_num) (Nat.factorial_pos k)
  exact le_trans (by norm_num) t

theorem denom_mono (k : ℕ) : denom k ≤ denom (k+1) :=
  pow_le_pow_right₀ (by norm_num) (Nat.factorial_le (by omega))

theorem choose_denom (hq : 0 < q) :
    ∃ k : ℕ, 3 ≤ k ∧ (q:ℝ) < denom k ∧ denom (k+1) ≤ Real.exp ((24*Real.log 10)*q) := by
  obtain ⟨k,hk,h,p⟩ := select_scale hq
  refine ⟨k,hk,by unfold denom; exact_mod_cast h,?_⟩
  rw [show 24*Real.log 10*(q:ℝ) = ↑(24*q : ℕ)*Real.log 10 by push_cast;ring,
    Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  exact pow_le_pow_right₀ (by norm_num) p

end ANNS.ChapterIII.Kazama.Factorial
