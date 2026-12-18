module

public import Oka.LiftKernelFirst
public import Oka.LiftKernelLocus

/-! Signed tails of a locally bounded sequence of dimensions. The definition agrees with each sufficiently long finite alternating sum. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Perfect
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
variable {Y : Type} {h : ℕ → Y → ℕ} {p : Y} {n m : ℕ}

def alternating (h : ℕ → Y → ℕ) (n : ℕ) (p : Y) : ℤ :=
  ∑ᶠ i : ℕ, (-1 : ℤ) ^ i * (h (n+i) p : ℤ)

abbrev euler (h : ℕ → Y → ℕ) := alternating h 0

theorem alternating_sum (n : ℕ) (z : ∀ i ≥ n+m, h i p = 0) :
    alternating h n p = ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (h (n+i) p : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  refine Finset.mem_range.mpr (lt_of_not_ge fun w => hi ?_)
  simp only [z (n+i) (Nat.add_le_add_left w n),Nat.cast_zero,mul_zero]

theorem alternating_zero (z : ∀ i ≥ n, h i p = 0) : alternating h n p = 0 :=
  finsum_eq_zero_of_forall_eq_zero fun i => by simp [z (n+i) (Nat.le_add_right n i)]

theorem alternating_step (z : ∀ i ≥ m, h i p = 0) (n : ℕ) :
    alternating h n p + alternating h (n+1) p = (h n p : ℤ) := by
  rw [alternating_sum (m := m+1) n (fun i hi => z i (by omega)),
    alternating_sum (m := m) (n+1) (fun i hi => z i (by omega)),Finset.sum_range_succ']
  have e : (∑ i ∈ Finset.range m, (-1 : ℤ) ^ (i+1) * (h (n+(i+1)) p : ℤ)) =
      -∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (h (n+1+i) p : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n+(i+1) = n+1+i by omega,pow_succ,mul_neg_one,neg_mul]
  rw [e,pow_zero,one_mul,Nat.add_zero]
  abel

theorem euler_sum (z : ∀ i ≥ m, h i p = 0) :
    euler h p = ∑ i ∈ Finset.range m, (-1 : ℤ) ^ i * (h i p : ℤ) := by
  simpa only [Nat.zero_add] using alternating_sum (h := h) (p := p) (m := m) 0
    (fun i hi => z i (by simpa only [Nat.zero_add] using hi))
end Oka.Grauert.Perfect
