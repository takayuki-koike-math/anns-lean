module

public import ANNSUedaBridge.CremerDivergence

/-! # ANNS III.3.15. Comparison of the polynomial degree of the iterate with the index. -/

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
theorem denom_ge (p : 2 ≤ d) (n : ℕ) : (n:ℝ) ≤ ((d^n-1:ℕ):ℝ) := by
  have a : n < d^n := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left p n)
  exact_mod_cast (show n ≤ d^n-1 by omega)

theorem log_index : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem constant_index (C : ℝ) : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

theorem polynomial_index (C τ : ℝ) :
    Tendsto (fun n : ℕ => (|Real.log C| + τ*Real.log (n:ℝ))/n) atTop (𝓝 0) := by
  simp only [add_div,mul_div_assoc]
  simpa only [mul_zero,add_zero] using (constant_index |Real.log C|).add
    (log_index.const_mul τ)
end CremerMeasure
end
end ANNS.ChapterIII.Dynamics
