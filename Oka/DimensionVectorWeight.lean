module

public import Oka.DimensionVectorJump

/-! Finite weighted sums detect all componentwise decreases on exactly those indices with positive weight. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVector
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {h : Y → ℕ → ℕ} {p : Y} {m : ℕ} {v w : ℕ → ℕ}

def weighted (c v : ℕ → ℕ) : ℕ := ∑ᶠ i, c i * v i

variable (c : ℕ → ℕ)

theorem weighted_eq (e : Ends v m) :
    weighted c v = ∑ i ∈ Finset.range m, c i * v i := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact Finset.mem_range.mpr (lt_of_not_ge fun r => hi (by simp only [e i r,mul_zero]))

theorem weighted_le (e : Ends v m) (l : w ≤ v) : weighted c w ≤ weighted c v := by
  rw [weighted_eq c e,weighted_eq c (e.mono l)]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (c i) (l i)

theorem weighted_lt (e : Ends v m) (l : w ≤ v) {i : ℕ} (r : 0 < c i) (s : w i < v i) :
    weighted c w < weighted c v := by
  rw [weighted_eq c e,weighted_eq c (e.mono l)]
  refine Finset.sum_lt_sum (fun j _ => Nat.mul_le_mul_left (c j) (l j))
    ⟨i,Finset.mem_range.mpr ?_,Nat.mul_lt_mul_of_pos_left s r⟩
  exact lt_of_not_ge fun t => (Nat.not_lt_zero _) (s.trans_eq (e i t))

theorem weighted_eq_iff (e : Ends v m) (l : w ≤ v) :
    weighted c w = weighted c v ↔ ∀ i, 0 < c i → w i = v i := by
  refine ⟨fun t i r => (l i).eq_or_lt.resolve_right
    (fun s => (weighted_lt c e l r s).ne t),fun t => ?_⟩
  rw [weighted_eq c e,weighted_eq c (e.mono l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases r : 0 < c i
  · rw [t i r]
  · rw [Nat.eq_zero_of_not_pos r,zero_mul,zero_mul]

theorem weighted_min (e : Ends v m) (l : w ≤ v) :
    weighted c v ≤ weighted c w ↔ ∀ i, 0 < c i → w i = v i :=
  ⟨fun t => (weighted_eq_iff c e l).mp ((weighted_le c e l).antisymm t),
    fun t => ((weighted_eq_iff c e l).mpr t).ge⟩
end Oka.Grauert.DimensionVector
