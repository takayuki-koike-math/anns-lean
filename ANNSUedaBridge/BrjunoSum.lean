module

public import ANNSUedaBridge.BrjunoLogCharge

/-! # ANNS III.3.12. Summing the contribution of the scales over arbitrary partitions -/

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

namespace Brjuno
open SiegelMajorant
variable {e : ℕ → ℝ} {q r : ℝ} {k n m i j N : ℕ}


variable {Q : ℕ → ℝ}


theorem reserve_sum (e Q : ℕ → ℝ) (N : ℕ) (xs : List ℕ) :
    (xs.map (reserve e Q N)).sum = ∑ i ∈ Finset.range N,
      weight Q i * (xs.map (budget e (Q i))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add,Finset.sum_add_distrib]
    rfl

theorem reserve_nonneg (h : Returns e Q) (N n : ℕ) : 0 ≤ reserve e Q N n :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.weight_nonneg i) (budget_nonneg _ _ _)

theorem reserve_step (h : Returns e Q) (N : ℕ) {xs : List ℕ} (w : deltaAdmissible n xs) :
    cost e Q N n + (xs.map (reserve e Q N)).sum ≤ reserve e Q N n := by
  rw [reserve_sum,cost,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((h.scale i).partition w) (h.weight_nonneg i)

theorem reserve_bound (h : Returns e Q) (b : Condition Q) (N n : ℕ) :
    reserve e Q N n ≤ (4 * ∑' i, weight Q i) * n := by
  calc
    _ ≤ ∑ i ∈ Finset.range N, weight Q i * (4*(n:ℝ)) :=
      Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (budget_linear (h.pos i) e n) (h.weight_nonneg i)
    _ ≤ (∑' i, weight Q i) * (4*(n:ℝ)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (Summable.sum_le_tsum _ (fun i _ => h.weight_nonneg i) b)
        (by positivity)
    _ = _ := by ring

end Brjuno

end
end ANNS.ChapterIII.Dynamics
