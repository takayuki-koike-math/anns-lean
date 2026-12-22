module

public import ANNSUedaBridge.NewtonIterates
public import ANNSUedaBridge.HermanScale

/-! # ANNS III.3.13(i). Bringing an arbitrary germ into the initial Newton ball. -/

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
namespace Newton
open Schroeder SmallCycles
variable {μ z w : ℂ} {f u T : ℂ → ℂ} {r s d ε M C : ℝ} {n N : ℕ}

open Schwarzian.Space

/-- The scaling is the one used in the Schwarzian proof. No restriction
on the quadratic term is needed here. -/
theorem shrink (h : AnalyticAt ℂ f 0) (e : f 0 = 0) (l : deriv f 0 = μ)
    (hr : r ≤ 1) (he : 0 < ε) :
    ∃ δ : ℂ, δ ≠ 0 ∧ Rotation μ (scale δ f) r ε := by
  have p : ‖dslope f 0 0 - μ‖ < ε := by rw [dslope_same,l,sub_self,norm_zero]; exact he
  obtain ⟨s,hs,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.eventually_analyticAt.and
    ((((h.dslope 0).continuousAt.sub continuousAt_const).norm).eventually (gt_mem_nhds p)))
  let δ := (s:ℂ)
  have k : δ ≠ 0 := by unfold δ; exact_mod_cast hs.ne'
  have m (z : ℂ) (hz : z ∈ closedBall (0:ℂ) r) : δ*z ∈ closedBall (0:ℂ) s := by
    rw [mem_closedBall_zero_iff,norm_mul,show ‖δ‖ = s by simp [δ,abs_of_pos hs]]
    exact mul_le_of_le_one_right hs.le ((mem_closedBall_zero_iff.mp hz).trans hr)
  have b (z : ℂ) : scale δ f z = z * dslope f 0 (δ*z) := by
    apply mul_left_cancel₀ k
    change δ*(δ⁻¹ * f (δ*z)) = _
    rw [mul_inv_cancel_left₀ k,← mul_assoc,Jet.slope,e,sub_zero]
  refine ⟨δ,k,?_,by rw [b,zero_mul],?_,?_⟩
  · intro z hz
    exact analyticAt_const.mul (((t (m z hz)).1).comp
      (f := fun z => δ*z) (analyticAt_const.mul analyticAt_id))
  · have w : HasDerivAt (fun z => δ⁻¹ * f (δ*z)) (δ⁻¹ * (μ*δ)) 0 := by
      have g : HasDerivAt f μ (δ*0) := by rw [mul_zero,← l]; exact h.differentiableAt.hasDerivAt
      simpa only [mul_one] using!
        ((g.comp (0:ℂ) ((hasDerivAt_id' _).const_mul δ)).const_mul δ⁻¹)
    rw [mul_comm μ,inv_mul_cancel_left₀ k] at w
    exact w.deriv
  intro z hz
  rw [b,mul_comm μ,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((mem_closedBall_zero_iff.mp hz).trans hr)).trans
    (show ‖dslope f 0 (δ*z) - μ‖ < ε from (t (m z hz)).2).le

end Newton
end
end ANNS.ChapterIII.Dynamics
