module

public import ANNSUedaBridge.QuadraticLogarithm

/-! # ANNS III.3.12. Unconditional divergence and non-linearization for rapidly growing denominators. -/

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
open SmallCycles
variable {θ : ℝ} {μ c : ℂ} {f g h : ℂ → ℂ} {n : ℕ}

open Brjuno

/-- An unconditional consequence. Unlike (255), this controls one convergent
at a time and has the degree of the q-th iterate in the denominator. -/
theorem Linearizable.growth_bound (l : Linearizable θ) (h : Irrational θ) :
    ∃ C : ℝ, ∀ n, Real.log (denoms θ (n+1)) ≤ C * (2:ℝ) ^ index θ n := by
  obtain ⟨r,p,w⟩ := l.positive_bound h
  refine ⟨|Real.log (2 * Real.pi)| + |Real.log r|,fun n => ?_⟩
  refine (convergent_log h p w n).trans ?_
  rw [add_mul,sub_eq_add_neg,← mul_neg]
  have hi : 1 ≤ (2:ℝ)^index θ n := one_le_pow₀ (by norm_num)
  apply add_le_add ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hi))
  rw [mul_comm]
  have t : ((2 ^ index θ n - 1:ℕ):ℝ) ≤ (2:ℝ) ^ index θ n := by
    exact_mod_cast Nat.sub_le (2 ^ index θ n) 1
  exact mul_le_mul (neg_le_abs _) t (Nat.cast_nonneg _) (abs_nonneg _)

theorem rapid_growth (h : Irrational θ)
    (v : ∀ C : ℝ, ∃ n, C * (2:ℝ) ^ index θ n < Real.log (denoms θ (n+1))) :
    ¬ Linearizable θ ∧ ¬ IsBrjuno θ := by
  have u : ¬ Linearizable θ := by
    intro l
    obtain ⟨C,t⟩ := l.growth_bound h
    obtain ⟨n,hv⟩ := v C
    exact hv.not_ge (t n)
  exact ⟨u,fun b => u (of_brjuno h b)⟩

end Quadratic
end
end ANNS.ChapterIII.Dynamics
