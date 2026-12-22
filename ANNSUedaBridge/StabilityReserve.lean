module

public import ANNSUedaBridge.StabilityWeight

/-! # ANNS III.3.11. One finite budget controls every admissible splitting. -/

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
namespace Stability
open SiegelMajorant Brjuno
variable {e : ℕ → ℝ} {K : ℝ} {i j k n N : ℕ}


def potential (e : ℕ → ℝ) (K : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | N+1, n => potential e K N n + fee K N * budget (test e K N) (size K N) n

theorem potential_sum (e : ℕ → ℝ) (K : ℝ) (N : ℕ) (xs : List ℕ) :
    (xs.map (potential e K (N+1))).sum = (xs.map (potential e K N)).sum +
      fee K N * (xs.map (budget (test e K N) (size K N))).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,potential,ih,List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    ring

theorem Spaced.reserve (h : Spaced e K) (N : ℕ) (hn : 2 ≤ n)
    {xs : List ℕ} (w : deltaAdmissible n xs) :
    toll (e (n-1)) N + (xs.map (potential e K N)).sum ≤ potential e K N n := by
  induction N with
  | zero =>
    have u : potential e K 0 = fun _ => 0 := rfl
    rw [u]
    simp [toll]
  | succ i ih =>
    rw [potential_sum,potential]
    have r := mul_le_mul_of_nonneg_left ((h.scale i).partition w) (fee_nonneg h.pos i)
    linarith only [h.increment i hn,ih,r]

theorem Spaced.step (h : Spaced e K) (hn : 2 ≤ n) (v : (n:ℝ) ≤ 2^N)
    {xs : List ℕ} (w : deltaAdmissible n xs) :
    -Real.log (e (n-1)) + (xs.map (potential e K N)).sum ≤ potential e K N n := by
  have a := h.divisor (by omega : 0 < n-1)
  have b := h.reserve N hn w
  have d : ((n-1:ℕ):ℝ) ≤ 2^N := (Nat.cast_le.mpr (Nat.sub_le n 1)).trans v
  have f := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) d 2) a.le
  rw [← pow_mul,mul_comm N,pow_mul,show (2:ℝ)^2 = 4 by norm_num] at f
  have m := Real.log_nonneg (show 1 ≤ e (n-1)*4^N from
    (one_le_pow₀ h.one).trans ((h.gap (n-1) (by omega)).trans f))
  rw [Real.log_mul a.ne' (by positivity),Real.log_pow] at m
  rwa [toll,min_eq_left (by linarith : -Real.log (e (n-1)) ≤ (N:ℝ)*Real.log 4)] at b

end Stability
end
end ANNS.ChapterIII.Dynamics
