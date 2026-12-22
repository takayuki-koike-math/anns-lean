module

public import ANNSUedaBridge.GaussSum

/-! # ANNS III.3.12. Summation of the angle series and comparison with denominators. -/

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
namespace Renormalization
open GenContFract Brjuno ANNS.ChapterIII.SmallCycles
variable {θ x A r s C : ℝ} {n m i j N : ℕ}


theorem gauss_series (h : Irrational θ) (d : Good (rot θ) r) : Summable (term θ) := by
  obtain ⟨C,hc,g⟩ := gauss_estimate
  have w : ∀ n : ℕ, ∑ i ∈ Finset.range n, term θ i ≤
      - Real.log r + C * ∑' i, beta θ i := by
    intro n
    obtain ⟨s,p,e⟩ := gauss_partial h d g n
    have t := (beta_summable h).sum_le_tsum (Finset.range n)
      (fun i _ => (beta_pos h i).le)
    have b := mul_nonpos_of_nonneg_of_nonpos (beta_pos h n).le
      (Real.log_nonpos p.pos.le p.small)
    linarith only [e,b,mul_le_mul_of_nonneg_left t hc]
  exact summable_of_sum_range_le (term_nonneg h) w

theorem log_next_den (h : Irrational θ) (n : ℕ) :
    Real.log (denoms θ (n+1)) ≤ Real.log (alpha θ n)⁻¹ +
      (Real.log 2 + 2)*Real.sqrt (denoms θ n) := by
  have b := total_bounds h n
  have hp := den_pos θ n
  have ha := (inv_large θ h n)
  have p := zero_lt_one.trans ha
  have t := (total_bounds h (n+1)).1
  rw [total_rec h] at t
  have ht := Real.log_le_log (den_pos θ (n+1))
    (t.trans (mul_le_mul_of_nonneg_left b.2 p.le))
  rw [Real.log_mul p.ne' (by positivity),Real.log_mul two_ne_zero hp.ne'] at ht
  have hv := Real.one_le_sqrt.mpr (den_one θ n)
  have hc := le_mul_of_one_le_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hv
  linarith only [ht,hc,log_root (den_one θ n)]

end Renormalization
end
end ANNS.ChapterIII.Dynamics
