module

public import Oka.CurveBounds

/-! Finite alternating sums with local degree bounds and cancellation of neighbouring correction terms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Curve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000



def alternating (d : ℕ → ℕ) : ℤ := ∑ᶠ i : ℕ, (-1 : ℤ)^i * (d i : ℤ)

theorem alternating_eq {d : ℕ → ℕ} {m : ℕ} (hd : ∀ i ≥ m, d i = 0) :
    alternating d = ∑ i ∈ Finset.range m, (-1 : ℤ)^i * (d i : ℤ) := by
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply Finset.mem_range.mpr
  by_contra! h
  exact hi (by dsimp only; rw [hd i h,Nat.cast_zero,mul_zero])

theorem alternating_range {d r e : ℕ → ℕ} (hd : ∀ i, d i = r i + e i + e (i+1)) (m : ℕ) :
    (∑ i ∈ Finset.range m, (-1 : ℤ)^i * (d i : ℤ)) + (-1 : ℤ)^m * (e m : ℤ) =
      (∑ i ∈ Finset.range m, (-1 : ℤ)^i * (r i : ℤ)) + e 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,pow_succ,hd m,Nat.cast_add,Nat.cast_add]
    linear_combination ih

theorem alternating_cancel {d r e : ℕ → ℕ} (hd : ∀ i, d i = r i + e i + e (i+1))
    (h0 : e 0 = 0) {m : ℕ} (hb : ∀ i ≥ m, r i = 0 ∧ e i = 0) :
    alternating d = alternating r := by
  have hz (i : ℕ) (hi : m ≤ i) : d i = 0 := by
    rw [hd,(hb i hi).1,(hb i hi).2,(hb (i+1) (by omega)).2]
  rw [alternating_eq hz,alternating_eq (fun i hi => (hb i hi).1)]
  simpa only [(hb m le_rfl).2,h0,Nat.cast_zero,mul_zero,add_zero] using alternating_range hd m

end Oka.Grauert.Curve
