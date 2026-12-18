module

public import Oka.HyperFiltrationSize

/-! Alternating sums with a left endpoint in any integer degree and an exact nonnegative final error. -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex Oka.Grauert.Hyper Oka.Grauert.AnalyticSpace.Cohomology.Double
open scoped Classical
namespace Oka.Grauert.Hyper.Numeric
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 139000
variable (a n : ℤ) (v h t : ℤ → ℕ)

def euler : ℤ := ∑ q ∈ Finset.Icc a n, sign q * (v q : ℤ)

def partialEuler : ℤ := sign n * euler a n v

theorem euler_step (g : a ≤ n+1) :
    euler a (n+1) v = euler a n v + sign (n+1) * (v (n+1) : ℤ) := by
  have d : Finset.Icc a (n+1) = insert (n+1) (Finset.Icc a n) := by
    ext
    simp only [Finset.mem_insert,Finset.mem_Icc]
    omega
  unfold euler
  rw [d,Finset.sum_insert (by simp),add_comm]

theorem sign_step : sign (n+1) = -sign n := by
  unfold sign
  split_ifs <;> omega

theorem sign_square : sign n * sign n = 1 := by
  unfold sign
  split <;> decide

variable (l : ∀ q, q < a → t q = 0) (b : ∀ q, a ≤ q → v q = h q + t (q-1) + t q)
include l b

theorem euler_balance :
    euler a n v = euler a n h + sign n * (t n : ℤ) := by
  induction n using Int.inductionOn' (b := a-1) with
  | zero =>
    simp only [euler,Finset.Icc_eq_empty_of_lt (show a-1 < a by omega),l (a-1) (by omega),
      Nat.cast_zero,mul_zero,add_zero,Finset.sum_empty]
  | succ n e ih =>
    have g : a ≤ n+1 := by omega
    rw [euler_step a n v g,euler_step a n h g,ih,b _ g,add_sub_cancel_right,
      Nat.cast_add,Nat.cast_add,mul_add,mul_add,sign_step]
    ring
  | pred n e _ =>
    simp only [euler,Finset.Icc_eq_empty_of_lt (show n-1 < a by omega),l (n-1) (by omega),
      Nat.cast_zero,mul_zero,add_zero,Finset.sum_empty]

theorem partial_balance :
    partialEuler a n v = partialEuler a n h + (t n : ℤ) := by
  unfold partialEuler
  rw [euler_balance a n v h t l b,mul_add,← mul_assoc,sign_square,one_mul]
end Oka.Grauert.Hyper.Numeric
