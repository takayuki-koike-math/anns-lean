module

public import ANNSUedaBridge.TransferScale

/-! # ANNS III.3.12. Construction of a suitable rescaling of every germ. -/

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


theorem exists_scale (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0) (hu : ‖deriv f 0‖ = 1) :
    ∃ r : ℝ, Scale f r := by
  obtain ⟨K,U,hU,hK⟩ := hf.deriv.hasStrictFDerivAt.exists_lipschitzOnWith
  have h : ‖dslope f 0 0‖ < 2 := by rw [dslope_same,hu]; norm_num
  obtain ⟨s,hs,he⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hf.eventually_analyticAt.and (((hf.dslope 0).continuousAt.norm.eventually
      (gt_mem_nhds h)).and hU))
  let r := min (s/4) (1 / ((K:ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hl : closedBall (0 : ℂ) (r*4) ⊆ closedBall 0 s := closedBall_subset_closedBall
    ((le_div_iff₀ (by norm_num : (0:ℝ) < 4)).mp (min_le_left _ _))
  have hk : (K:ℝ)*r ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans
      ((le_div_iff₀ (by positivity : (0:ℝ) < (K:ℝ)+1)).mp (min_le_right _ _))
  refine ⟨r,scale_of_lipschitz hr hz hu (fun _ ht => (he (hl ht)).1)
    (fun _ ht => (show ‖_‖ < (2:ℝ) from (he (hl ht)).2.1).le) K.coe_nonneg hk ?_⟩
  intro z h₁ w h₂
  simpa only [dist_eq_norm] using hK.dist_le_mul z (he (hl h₁)).2.2 w (he (hl h₂)).2.2

end Transfer
end
end ANNS.ChapterIII.Dynamics
