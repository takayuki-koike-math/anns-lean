module

public import ANNSUedaBridge.DilationWeight

/-! # ANNS IV.3.4. Taylor coefficients after multiplication by the linear coordinate. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Homogeneous

theorem shift {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (n : ℕ) :
    coeff (n+1) (fun t => t * f t) = coeff n f := by
  have t : ContDiffAt ℂ (n+1 : ℕ) (fun z : ℂ => z) 0 := contDiffAt_id
  unfold coeff
  rw [iteratedDeriv_fun_mul t h.contDiffAt, Finset.sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero,ite_eq_left rfl,mul_one,Nat.choose_one_right,Nat.add_sub_cancel,
      Nat.factorial_succ,Nat.cast_mul,mul_inv_rev,← mul_assoc,inv_mul_cancel_right₀]
    exact_mod_cast Nat.succ_ne_zero n
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero,ite_eq_right hi,mul_zero,zero_mul]
  · intro u
    exact (u (Finset.mem_range.mpr (by omega))).elim

theorem shift_scaled {f : ℂ → ℂ} (h : AnalyticAt ℂ f 0) (n : ℕ) (c : ℂ) :
    coeff (n+1) (fun t => t*c*f t) = c * coeff n f := by
  simp_rw [mul_assoc]
  rw [shift (f:=fun z => c * f z) (analyticAt_const.mul h)]
  unfold coeff
  rw [iteratedDeriv_const_mul_field]
  ring

end Homogeneous
end
end ANNS.ChapterIV.JetTopology
