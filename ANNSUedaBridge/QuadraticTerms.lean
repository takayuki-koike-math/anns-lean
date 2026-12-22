module

public import ANNSUedaBridge.TransferPowerGap
public import ANNSUedaBridge.BrjunoConvergentReturn

/-! # ANNS III.3.12. Linear growth of the logarithm of the next denominator. -/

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

namespace Quadratic
open SmallCycles Brjuno Schroeder
variable {θ : ℝ}

theorem Linearizable.exponential (l : Linearizable θ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ q : ℕ, 0 < q → t^q ≤ gap (rot θ) q := by
  obtain ⟨_,hg⟩ := l
  exact Transfer.exponential_gap (rot_norm θ) hg

/-- A necessary condition on *each* term in (255), with no finite
Brjuno-sum estimate as an input. -/
theorem Linearizable.term_bound (l : Linearizable θ) (h : Irrational θ) :
    ∃ C : ℝ, ∀ n, weight (denoms θ) n ≤ C := by
  obtain ⟨t,hp,_,ht⟩ := l.exponential
  refine ⟨|Real.log (2*Real.pi)| - Real.log t,fun n => ?_⟩
  have w := Real.log_le_log (pow_pos hp (index θ n))
    ((ht _ (index_pos h n)).trans (return_upper h n))
  rw [Real.log_pow,index_cast h n,Real.log_div (by positivity) (den_pos θ _).ne'] at w
  have p := (le_abs_self (Real.log (2*Real.pi))).trans
    (le_mul_of_one_le_right (abs_nonneg _) (den_one θ n))
  rw [weight,div_le_iff₀ (den_pos _ _)]
  linarith only [w,p]

theorem Linearizable.linear_growth (l : Linearizable θ) (h : Irrational θ) :
    ∃ C : ℝ, ∀ n, Real.log (denoms θ (n+1)) ≤ C * denoms θ n := by
  obtain ⟨C,hC⟩ := l.term_bound h
  exact ⟨C,fun n => (div_le_iff₀ (den_pos θ n)).mp (hC n)⟩

theorem unbounded_terms (h : Irrational θ)
    (v : ∀ C : ℝ, ∃ n, C < weight (denoms θ) n) : ¬ Linearizable θ ∧ ¬ IsBrjuno θ := by
  have u : ¬ Linearizable θ := by
    intro l
    obtain ⟨C,t⟩ := l.term_bound h
    obtain ⟨n,hn⟩ := v C
    exact hn.not_ge (t n)
  exact ⟨u,fun b => u (of_brjuno h b)⟩

theorem small_divisors (h : Irrational θ)
    (v : ∀ t : ℝ, 0 < t → t < 1 → ∃ q : ℕ, 0 < q ∧ gap (rot θ) q < t^q) :
    ¬ Linearizable θ ∧ ¬ IsBrjuno θ := by
  have u : ¬ Linearizable θ := by
    intro l
    obtain ⟨t,hp,ht,w⟩ := l.exponential
    obtain ⟨q,hq,h'⟩ := v t hp ht
    exact h'.not_ge (w q hq)
  exact ⟨u,fun b => u (of_brjuno h b)⟩

end Quadratic

end
end ANNS.ChapterIII.Dynamics
