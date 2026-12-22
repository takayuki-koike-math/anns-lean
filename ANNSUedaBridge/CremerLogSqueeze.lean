module

public import ANNSUedaBridge.CremerLogBound

/-! # ANNS III.3.15. Squeezing the logarithm of the root between two null sequences. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace CremerMeasure
open MeasureTheory ANNS.ChapterIII.SmallCycles
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {θ A B C τ α : ℝ} {d n k N j : ℕ} {a : Angles} {μ : ℂ}
theorem log_squeeze (p : 2 ≤ d) (i : 0 < n) (j : ‖μ‖ = 1)
    (h : 0 < C) (v : 1 < τ) (u : C/(n:ℝ)^τ ≤ Schroeder.gap μ n) :
    0 < bound d μ n ∧
      -((|Real.log C| + τ*Real.log (n:ℝ))/n) ≤ Real.log (bound d μ n) ∧
      Real.log (bound d μ n) ≤ Real.log 2/n := by
  have l : (1:ℝ) ≤ n := by exact_mod_cast i
  have m := zero_lt_one.trans_le l
  obtain ⟨b,e,t⟩ := logarithmic_bound m j h u
  rw [bound,Real.log_rpow b,mul_comm _ (Real.log ‖1-μ^n‖),← div_eq_mul_inv]
  have q : 0 ≤ |Real.log C| + τ*Real.log (n:ℝ) :=
    add_nonneg (abs_nonneg _) (mul_nonneg (by linarith) (Real.log_nonneg l))
  have g := denom_ge p n
  have c := (m.trans_le g).le
  refine ⟨Real.rpow_pos_of_pos b _,?_,?_⟩
  · apply (neg_le_neg (div_le_div_of_nonneg_left q m g)).trans
    rw [← neg_div]
    exact div_le_div_of_nonneg_right e c
  exact (div_le_div_of_nonneg_right t c).trans
    (div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) m g)
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
