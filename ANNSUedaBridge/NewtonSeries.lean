module

public import ANNSUedaBridge.NewtonLoss

/-! # ANNS III.3.13(i). Absolute summation after a loss of radius. -/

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

def factor (N : ℕ) : ℝ := (2*((N:ℝ)+1))^(N+1)
def loss (N : ℕ) (d : ℝ) : ℝ := factor N / d^(N+1)

theorem factor_pos (N : ℕ) : 0 < factor N := by unfold factor; positivity

theorem loss_pos (N : ℕ) (hd : 0 < d) : 0 < loss N d :=
  div_pos (factor_pos _) (by positivity)

theorem sum_bound {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (b : ∀ j : ℕ, a j * r^j ≤ ε * (2*(j:ℝ))^N)
    (he : 0 ≤ ε) (hd : 0 < d) (hd' : d < r) (hr : r ≤ 1) :
    Summable (fun j => a j * (r-d)^j) ∧
    ∑' j, a j * (r-d)^j ≤ loss N d * ε := by
  let x := 1 - d / (N+1:ℝ)
  have l : 0 < (N+1:ℝ) := by positivity
  have xr : x < 1 := sub_lt_self _ (by positivity)
  have xp : 0 ≤ x := by
    unfold x
    rw [sub_nonneg,div_le_iff₀ l]
    linarith [(Nat.cast_nonneg (α := ℝ) N)]
  have q : 1-d ≤ x^(N+1) := by
    have y : -2 ≤ -(d / (N+1:ℝ)) := by unfold x at xp; linarith
    have w := one_add_mul_le_pow y (N+1)
    rw [Nat.cast_add,Nat.cast_one,mul_neg,mul_div_cancel₀ _ l.ne'] at w
    exact w
  have h : r-d ≤ r * x^(N+1) := by
    exact le_trans (by nlinarith : r-d ≤ r * (1-d)) (mul_le_mul_of_nonneg_left q (hd.trans hd').le)
  let K := 2 * (1-x)⁻¹
  have hp := sub_pos.mpr xr
  have hk : 0 < K := by unfold K; positivity
  have g := (hasSum_geometric_of_lt_one xp xr).mul_left (ε*K^N)
  have t (j : ℕ) : a j * (r-d)^j ≤ ε * K^N * x^j := by
    calc
      _ ≤ a j * (r*x^(N+1))^j := by gcongr; exact ha j
      _ = a j * r^j * (x^j)^(N+1) := by rw [mul_pow,mul_assoc,← pow_mul,← pow_mul,mul_comm j]
      _ ≤ ε * (2*(j:ℝ))^N * (x^j)^(N+1) := mul_le_mul_of_nonneg_right (b j) (by positivity)
      _ = ε * (2 * (j * x^j))^N * x^j := by rw [← mul_assoc (2:ℝ),mul_pow (2*(j:ℝ)),pow_succ (x^j)];ring
      _ ≤ _ := by unfold K; gcongr; exact geometric xp xr j
  have s := Summable.of_nonneg_of_le (fun j => mul_nonneg (ha j)
    (pow_nonneg (sub_nonneg.mpr hd'.le) j)) t g.summable
  refine ⟨s,(s.tsum_le_tsum t g.summable).trans (g.tsum_eq.le.trans ?_)⟩
  have w : (1-x)⁻¹ = (N+1:ℝ)/d := by unfold x; rw [sub_sub_cancel,inv_div]
  unfold K loss factor
  rw [w,← mul_div_assoc (2:ℝ),div_pow,pow_succ _ N,pow_succ d N]
  field_simp
  nlinarith [show 0 ≤ ε * (2*((N:ℝ)+1))^N * (N+1) by positivity]

end Newton
end
end ANNS.ChapterIII.Dynamics
