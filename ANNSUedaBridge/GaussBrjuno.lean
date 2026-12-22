module

public import ANNSUedaBridge.GaussSeries

/-! # ANNS III.3.12. The full convergent denominator sum in equation (255). -/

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


theorem weight_estimate (h : Irrational θ) (n : ℕ) :
    weight (denoms θ) n ≤ 2 * term θ n +
      (Real.log 2 + 2) * (Real.sqrt (denoms θ n))⁻¹ := by
  have hp := den_pos θ n
  have ht := total_pos h n
  have hv : Real.log (alpha θ n)⁻¹ / denoms θ n ≤ 2 * term θ n := by
    have b := (total_bounds h n).2
    have hc := Real.log_nonneg (inv_large θ h n).le
    rw [term,beta]
    field_simp
    rw [one_div]
    linarith only [mul_le_mul_of_nonneg_left b hc]
  rw [weight]
  refine (div_le_div_of_nonneg_right (log_next_den h n) hp.le).trans ?_
  rw [add_div]
  refine add_le_add hv (le_of_eq ?_)
  have hs := Real.sqrt_pos.mpr hp
  rw [mul_div_assoc,show Real.sqrt (denoms θ n)/denoms θ n =
      (Real.sqrt (denoms θ n))⁻¹ from ?_]
  field_simp
  exact Real.sq_sqrt hp.le

theorem of_gauss (h : Irrational θ) (s : Summable (term θ)) : IsBrjuno θ :=
  (isBrjuno_iff θ).mpr (Summable.of_nonneg_of_le (returns h).weight_nonneg
    (weight_estimate h) ((s.mul_left 2).add ((root_summable h).mul_left (Real.log 2 + 2))))

theorem Good.brjuno (h : Irrational θ) (d : Good (rot θ) r) : IsBrjuno θ :=
  of_gauss h (gauss_series h d)

end Renormalization
end
end ANNS.ChapterIII.Dynamics
