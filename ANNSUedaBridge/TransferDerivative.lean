module

public import ANNSUedaBridge.TransferLocal

/-! # ANNS III.3.12. Control of the boundary and injectivity of the derivative. -/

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


theorem Scale.boundary (d : Scale f r) (ha : ‖a‖ ≤ r) (hz : ‖z‖ = 4) :
    4 < ‖pencil f (a,z)‖ := by
  have t := d.bound _ (in_scale ha (mem_closedBall_zero_iff.mpr hz.le))
  have h := norm_sub_le (pencil f (a,z)) (z * dslope f 0 (a*z))
  rw [show pencil f (a,z) - _ = z^2 by simp [pencil],norm_pow,norm_mul,hz] at h
  linarith only [h,t]

theorem Scale.inj (d : Scale f r) (ha : ‖a‖ ≤ r) :
    InjOn (deriv (fun z => pencil f (a,z))) (ball 0 4) := by
  intro z hz w hw h
  rw [pencil_deriv d.zero (d.analytic _ (in_scale ha (ball_subset_closedBall hz))),
    pencil_deriv d.zero (d.analytic _ (in_scale ha (ball_subset_closedBall hw)))] at h
  have t := d.diff a ha z hz w hw
  have e : deriv f (a*z) - deriv f (a*w) = 2*(w-z) := by linear_combination h
  rw [e,norm_mul,Complex.norm_ofNat,norm_sub_rev] at t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [t]))

theorem Scale.family (d : Scale f r) : Family (pencil f) r 4 := by
  have h : AnalyticOnNhd ℂ (pencil f) (closedBall 0 r ×ˢ closedBall 0 4) :=
    fun _ hp => pencil_analytic (d.analytic _ (in_scale (mem_closedBall_zero_iff.mp hp.1) hp.2))
  refine ⟨d.pos,h,?_,?_⟩
  · intro t ht
    have ht' := (mem_ball_zero_iff.mp ht).le
    refine ⟨by norm_num,fun z hz => (h (t,z) ⟨ball_subset_closedBall ht,hz⟩).comp₂
      (f := fun _ : ℂ => t) (g := id) (x := z) analyticAt_const analyticAt_id,
      by simp [pencil],fun _ => d.boundary ht',?_⟩
    exact fun _ hz _ hw h₁ h₂ => d.inj ht' hz hw (h₁.trans h₂.symm)
  · intro t ht
    rw [pencil_deriv d.zero (d.analytic _ (in_scale (mem_ball_zero_iff.mp ht).le
      (mem_closedBall_self (by norm_num)))),mul_zero,mul_zero,add_zero,d.unit]

end Transfer
end
end ANNS.ChapterIII.Dynamics
