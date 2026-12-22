module

public import ANNSUedaBridge.FormalFactorial

/-! # ANNS IV.6.4–5. The prescribed unit of IV.6.4 converges only at zero. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace LinearTube.PowerGerm
theorem factorial_terms (w : ℂ) (z : w ≠ 0) :
    ∀ᶠ n : ℕ in atTop,1 < ‖PowerSeries.coeff n factorialSeries * w ^ n‖ := by
  have v : 0 < ‖w‖ := norm_pos_iff.mpr z
  have t := FloorSemiring.tendsto_pow_div_factorial_atTop ‖w‖⁻¹
  filter_upwards [t.eventually (gt_mem_nhds zero_lt_one)] with n h
  rw [coeff_factorialSeries,norm_mul,Complex.norm_natCast,norm_pow]
  rw [div_lt_iff₀ (by positivity),one_mul,inv_pow] at h
  exact (div_lt_iff₀ (pow_pos v n)).mp (by rw [one_div];exact h)

theorem summable_factorial_iff (w : ℂ) :
    Summable (fun n : ℕ => PowerSeries.coeff n factorialSeries * w ^ n) ↔ w = 0 := by
  constructor
  · intro h
    by_contra z
    obtain ⟨n,b,e⟩ := ((factorial_terms w z).and
      (h.tendsto_atTop_zero.norm.eventually
        (gt_mem_nhds (show ‖(0 : ℂ)‖ < 1 by simp)))).exists
    exact b.not_ge e.le
  rintro rfl
  apply summable_of_ne_finset_zero (s:={0})
  intro n h
  rw [zero_pow (show n ≠ 0 by simpa using h),mul_zero]
end LinearTube.PowerGerm
end
end ANNS.ChapterIV.JetTopology
