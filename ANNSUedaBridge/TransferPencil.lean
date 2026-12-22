module

public import ANNSUedaBridge.TransferDerivative

/-! # ANNS III.3.12. Returning from a small parameter to large quadratic perturbations. -/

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
namespace Transfer
variable {r s R K δ : ℝ} {a b c z w μ : ℂ} {f g ρ : ℂ → ℂ} {m n : ℕ}


/-- The original germ with variable quadratic coefficient. -/
def vary (f : ℂ → ℂ) (c z : ℂ) : ℂ := f z + c*z^2

theorem vary_iterate (hz : f 0 = 0) (a : ℂ) (n : ℕ) (z : ℂ) :
    (vary f a⁻¹)^[n] (a*z) = a * (fun w => pencil f (a,w))^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply',ih,pencil_scale hz,vary]
    field_simp

theorem vary_bound (hz : f 0 = 0) (hs : 0 < s)
    (h : ∀ a : ℂ, ‖a‖ = s → Confined (fun z => pencil f (a,z)) δ 4)
    (hc : ‖c‖ = s⁻¹) : Confined (vary f c) (s*δ) (s*4) := by
  have ha : ‖c⁻¹‖ = s := by rw [norm_inv,hc,inv_inv]
  have hn := norm_ne_zero_iff.mp (ha.trans_ne hs.ne')
  intro n z hz'
  have ht : z / c⁻¹ ∈ ball 0 δ := by
    rw [mem_ball_zero_iff,norm_div,ha,div_lt_iff₀ hs,mul_comm]
    exact mem_ball_zero_iff.mp hz'
  have he := vary_iterate hz c⁻¹ n (z/c⁻¹)
  rw [inv_inv,mul_div_cancel₀ _ hn] at he
  rw [mem_ball_zero_iff,he,norm_mul,ha]
  exact mul_lt_mul_of_pos_left (mem_ball_zero_iff.mp (h c⁻¹ ha n ht)) hs

end Transfer
end
end ANNS.ChapterIII.Dynamics
