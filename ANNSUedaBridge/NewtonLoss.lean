module

public import ANNSUedaBridge.SchroederSmallDivisors

/-! # ANNS III.3.13(i). Integer exponent for the homological equation. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

/-- The estimates needed by the Newton method, without any control of products. -/
structure Arithmetic (μ : ℂ) (N : ℕ) : Prop where
  unit : ‖μ‖ = 1
  simple : ∀ n : ℕ, 2 ≤ n → μ - μ^n ≠ 0
  size : ∀ n : ℕ, 2 ≤ n → ‖μ - μ^n‖⁻¹ ≤ (2*(n:ℝ))^N

theorem arithmetic {θ : ℝ} (h : ANNS.ChapterI.Diophantine θ) :
    ∃ N : ℕ, Arithmetic (rot θ) N := by
  obtain ⟨α,h⟩ := divisors h
  have l (n : ℕ) (hn : 2 ≤ n) :
      (2 * ((n-1:ℕ):ℝ))^(-α) ≤ ‖rot θ - rot θ ^ n‖ := by
    rw [norm_sub_rev]
    exact (h.lower (n-1) (by omega)).trans (h.denominator _ hn)
  refine ⟨⌈α⌉₊, rot_norm _, ?_, ?_⟩
  · intro n hn
    have hp : 0 < n - 1 := by omega
    exact norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (l n hn))
  intro n hn
  have hp : 1 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ n-1)
  have h₁ := l n hn
  rw [Real.rpow_neg (by positivity)] at h₁
  have h₂ := one_div_le_one_div_of_le (by positivity) h₁
  rw [one_div,one_div,inv_inv] at h₂
  refine h₂.trans ((Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil α)).trans ?_)
  rw [Real.rpow_natCast]
  apply pow_le_pow_left₀ (by positivity)
  gcongr
  omega

theorem geometric {x : ℝ} (hx : 0 ≤ x) (hx' : x < 1) (n : ℕ) :
    n * x^n ≤ (1-x)⁻¹ := by
  have h := Finset.card_nsmul_le_sum (Finset.range n) (fun j => x^j) (x^n)
    (fun _ hj => pow_le_pow_of_le_one hx hx'.le (Finset.mem_range.mp hj).le)
  rw [Finset.card_range,nsmul_eq_mul] at h
  exact h.trans ((hasSum_geometric_of_lt_one hx hx').summable.sum_le_tsum _
    (fun _ _ => by positivity) |>.trans (hasSum_geometric_of_lt_one hx hx').tsum_eq.le)

end Newton
end
end ANNS.ChapterIII.Dynamics
