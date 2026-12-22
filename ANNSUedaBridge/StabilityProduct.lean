module

public import ANNSUedaBridge.StabilityLoss

/-! # ANNS III.3.11. The divisor product for a near rotation. -/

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


theorem Spaced.product (h : Spaced e K) (N : ℕ) (xs : List ℕ)
    (u : ∀ i ∈ xs, deltaSequence e i ≤ Real.exp (potential e K N i)) :
    vertexProduct (deltaSequence e) xs ≤ Real.exp ((xs.map (potential e K N)).sum) := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,Real.exp_add,vertexProduct]
    exact mul_le_mul (u i (by simp)) (ih (fun j hj => u j (List.mem_cons_of_mem i hj)))
      (spine_vertex_nonneg _ xs (fun j _ =>
        (deltaSequence_pos e (fun _ => h.divisor) j).le)) (Real.exp_pos _).le

theorem Spaced.finite (h : Spaced e K) (hn : 0 < n) (w : (n:ℝ) ≤ 2^N) :
    deltaSequence e n ≤ Real.exp (potential e K N n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hu : 2 ≤ n
    · obtain ⟨xs,hxs,eqn,_⟩ := deltaOmega_spec (deltaSequence e) n hu
      rw [deltaSequence_eq e n hu,eqn,div_eq_mul_inv,mul_comm]
      have y := h.product N xs (fun j hj =>
        ih j (delta_admissible_entry_lt _ _ hxs j hj) (hxs.2.2.1 j hj)
          ((Nat.cast_le.mpr (delta_entry_le_sum xs j hj)).trans (by rwa [hxs.2.1])))
      have g := Real.exp_le_exp.mpr (h.step hu w hxs)
      rw [Real.exp_add,Real.exp_neg,Real.exp_log (h.divisor (by omega : 0 < n-1))] at g
      exact (mul_le_mul_of_nonneg_left y (inv_nonneg.mpr
        (h.divisor (by omega : 0 < n-1)).le)).trans g
    have he : n = 1 := by omega
    rw [he,deltaSequence_one]
    exact Real.one_le_exp_iff.mpr (h.bounds _ _).1

theorem Spaced.delta (h : Spaced e K) (hn : 0 < n) :
    deltaSequence e n ≤ loss K ^ n := by
  have hn' : (n:ℝ) ≤ 2^n := by exact_mod_cast (show n < 2^n from Nat.lt_two_pow_self).le
  exact (h.finite hn hn').trans (h.upper n n)

end Stability
end
end ANNS.ChapterIII.Dynamics
