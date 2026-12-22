module

public import ANNSUedaBridge.BrjunoSum

/-! # ANNS III.3.12. Multiplicative majorants on a finite tree of recursive substitutions. -/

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


theorem vertex_estimate (h : Returns e Q) (N : ℕ) (xs : List ℕ)
    (p : ∀ i ∈ xs, deltaSequence e i ≤ Real.exp (reserve e Q N i)) :
    vertexProduct (deltaSequence e) xs ≤ Real.exp ((xs.map (reserve e Q N)).sum) := by
  induction xs with
  | nil => simp [vertexProduct]
  | cons i xs ih =>
    rw [List.map_cons,List.sum_cons,Real.exp_add,vertexProduct]
    exact mul_le_mul (p i (by simp)) (ih (fun j hj => p j (List.mem_cons_of_mem i hj)))
      (spine_vertex_nonneg _ xs (fun j _ => (deltaSequence_pos e h.divisor j).le))
      (Real.exp_pos _).le

theorem partial_bound (h : Returns e Q) (hn : 0 < n) (w : 2*(n:ℝ) ≤ Q N) :
    deltaSequence e n ≤ Real.exp (reserve e Q N n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hu : 2 ≤ n
    · obtain ⟨xs,hxs,eqn,_⟩ := deltaOmega_spec (deltaSequence e) n hu
      rw [deltaSequence_eq e n hu,eqn,div_eq_mul_inv,mul_comm]
      have t : (e (n-1))⁻¹ ≤ Real.exp (cost e Q N n) := by
        have r := Real.exp_le_exp.mpr (h.log_bound hu w)
        rwa [Real.exp_neg,Real.exp_log (h.divisor _ (by omega))] at r
      have y := vertex_estimate h N xs (fun j hj =>
        ih j (delta_admissible_entry_lt _ _ hxs j hj) (hxs.2.2.1 j hj)
          ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (delta_entry_le_sum xs j hj))
            (by norm_num : (0:ℝ) ≤ 2)).trans (by rwa [hxs.2.1])))
      refine (mul_le_mul t y (spine_vertex_nonneg _ xs
        (fun j _ => (deltaSequence_pos _ h.divisor j).le)) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (reserve_step h N hxs)
    have he : n = 1 := by omega
    rw [he,deltaSequence_one]
    exact Real.one_le_exp_iff.mpr (reserve_nonneg h _ _)

end Brjuno

end
end ANNS.ChapterIII.Dynamics
