module

public import ANNSUedaBridge.HermanDiophantine

/-! # ANNS III.3.11. Partial quotients obtained by exponentiating a sequence of repeated squares. -/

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
open ANNS.ChapterI
variable {v : ℕ → ℝ}

def power : ℕ → ℝ
  | 0 => 32
  | n+1 => power n ^ 2

theorem power_lower (n : ℕ) : 32 + (n:ℝ) ≤ power n := by
  induction n with
  | zero => simp [power]
  | succ n ih =>
    rw [power,Nat.cast_succ]
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]

theorem power_large (n : ℕ) : 32 ≤ power n :=
  (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (power_lower n)

theorem power_pos (n : ℕ) : 0 < power n := by linarith [power_large n]

def squareEntries (n : ℕ) := ⌈Real.exp (power n)⌉₊

theorem square_pos (n : ℕ) : 1 ≤ squareEntries n := Nat.ceil_pos.mpr (Real.exp_pos _)

theorem Entries.cost_sq (e : Entries θ squareEntries) (i : ℕ) :
    power i < cost θ i ∧ cost θ i ≤ power i + 2 :=
  e.exponential i rfl (power_pos i).le

theorem sq_exp (x : ℝ) (h : 0 ≤ x) : x^2 ≤ 4*Real.exp x := by
  have l : x/2 ≤ Real.exp (x/2) := by linarith [Real.add_one_le_exp (x/2)]
  have j := mul_self_le_mul_self (by linarith : 0 ≤ x/2) l
  rw [← Real.exp_add,add_halves] at j
  linarith

theorem Entries.sq_tempered (e : Entries θ squareEntries) : Tempered θ 6 := by
  intro i
  have h := (e.cost_sq (i+1)).2
  rw [power] at h
  have p := alpha_pos e.irr i
  have t : Real.exp (power i) ≤ (alpha θ i)⁻¹ :=
    (Nat.le_ceil (Real.exp (power i))).trans (e.lower i).le
  have v : cost θ (i+1) ≤ 6 * (alpha θ i)⁻¹ := by
    linarith [sq_exp _ (power_pos i).le,inv_large θ e.irr i]
  apply (mul_le_mul_of_nonneg_left v p.le).trans
  rw [mul_left_comm,mul_inv_cancel₀ p.ne',mul_one]

end Herman
end
end ANNS.ChapterIII.Dynamics
