module

public import ANNSUedaBridge.QuadraticTransfer

/-! # ANNS III.3.12. Uniform Cauchy estimates for all bounded germs on the unit disk. -/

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
variable {r s R K δ : ℝ} {a b c z w μ ζ : ℂ} {f g : ℂ → ℂ} {m n q : ℕ}


/-- Cauchy estimate on each smaller concentric closed disk, also at its edge. -/
theorem buffer (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hb : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ K) (hr : 0 < r)
    (hs : r+s ≤ R) (hz : z ∈ closedBall 0 s) : ‖deriv f z‖ ≤ K / r := by
  have h : closedBall z r ⊆ closedBall 0 R := closedBall_subset_closedBall'
    ((add_le_add_right (mem_closedBall.mp hz) r).trans hs)
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hr.ne']
    exact (hf.mono h).differentiableOn
  · exact fun _ hx => hb _ (h (sphere_subset_closedBall hx))

theorem unit_scale (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hz : f 0 = 0)
    (hu : ‖deriv f 0‖ = 1) (hb : ∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ 2) :
    Scale f (1/16) := by
  have h₂ : closedBall (0 : ℂ) (1/2) ⊆ closedBall 0 1 :=
    closedBall_subset_closedBall (by norm_num)
  have h₁ : closedBall (0 : ℂ) (1/16*4) ⊆ closedBall 0 (1/2) :=
    closedBall_subset_closedBall (by norm_num)
  have h₄ (z : ℂ) (h : z ∈ closedBall (0 : ℂ) (1/2)) : ‖deriv f z‖ ≤ 4 := by
    convert buffer hf hb (by norm_num : (0:ℝ) < 1/2) (by norm_num) h using 1
    norm_num
  have h₅ : AnalyticOnNhd ℂ (deriv f) (closedBall 0 (1/2)) :=
    fun z ht => (hf z (h₂ ht)).deriv
  have h₆ (z : ℂ) (h : z ∈ closedBall (0 : ℂ) (1/16*4)) : ‖deriv (deriv f) z‖ ≤ 16 := by
    convert buffer h₅ h₄ (by norm_num : (0:ℝ) < 1/4) (by norm_num) h using 1
    norm_num
  refine scale_of_lipschitz (K := 16) (by norm_num) hz hu (hf.mono (h₁.trans h₂))
    ?_ (by norm_num) (by norm_num) ?_
  · intro z ht
    have hm : MapsTo f (ball 0 1) (closedBall (f 0) 2) := by
      rw [hz]
      exact fun _ h => mem_closedBall_zero_iff.mpr (hb _ (ball_subset_closedBall h))
    simpa only [div_one] using Complex.norm_dslope_le_div_of_mapsTo_ball
      (hf.differentiableOn.mono ball_subset_closedBall) hm
      (closedBall_subset_ball (by norm_num) ht)
  · intro z ht w hw
    exact (convex_closedBall (0 : ℂ) _).norm_image_sub_le_of_norm_deriv_le
      (fun x hx => (h₅ x (h₁ hx)).differentiableAt) h₆ hw ht

end Transfer
end
end ANNS.ChapterIII.Dynamics
