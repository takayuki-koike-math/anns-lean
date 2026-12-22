module

public import ANNS.ChapterIII.LelongPoles

/-! # ANNS III.2.102. Uniform logarithmic comparisons give the closed upper level sets without Siu's theorem -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

theorem violation (h : ¬ Rate u x c) (hr : 0 < r) (M : ℝ) :
    ∃ y ∈ ball x r,y ≠ x ∧ (↑(M - c * (Real.log (r ^ 2) - logSqDist x y)) : WithBot ℝ) < u y := by
  by_contra! hn
  apply h
  refine ⟨M - c * Real.log (r ^ 2),?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr),self_mem_nhdsWithin] with y hy he
  refine (hn y hy he).trans_eq (congrArg (fun t : ℝ ↦ (t : WithBot ℝ)) ?_)
  ring

theorem varying_center (he : y ≠ x)
    (ht : (↑(M - c * (Real.log (r ^ 2) - logSqDist x y)) : WithBot ℝ) < u y) :
    ∀ᶠ z in 𝓝 x, (↑(M - c * (Real.log (r ^ 2) - logSqDist z y)) : WithBot ℝ) < u y := by
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ht)
  rw [← hq,WithBot.coe_lt_coe] at ht
  simp only [← hq,WithBot.coe_lt_coe]
  have hl : ContinuousAt (fun z ↦ logSqDist z y) x :=
    (((continuousAt_const.sub continuousAt_id).norm).pow 2).log
      (pow_ne_zero _ (norm_sub_pos_iff.mpr he).ne')
  exact (continuousAt_const.sub (continuousAt_const.mul
    (continuousAt_const.sub hl))).eventually (gt_mem_nhds ht)

variable [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
theorem Window.move (hw : Window D u x r M) {z : E} (hz : z ∈ ball x (r/2)) :
    Window D u z (r/2) M := by
  have hs : closedBall z (r/2) ⊆ closedBall x r := by
    intro y hy
    exact (dist_triangle y z x).trans (by linarith [mem_ball.mp hz,mem_closedBall.mp hy])
  exact ⟨half_pos hw.radius,hs.trans hw.inside,fun _ hy ↦ hw.bounded _ (hs hy)⟩

theorem upper [Nontrivial E] (h : Valid u x) : UpperSemicontinuousAt (number u) x := by
  intro c hc
  obtain ⟨D,ho,hx,hu,hd⟩ := id h
  obtain ⟨r,M,hw⟩ := window hu (ho.mem_nhds hx)
  obtain ⟨y,hy,he,ht⟩ := violation (mt h.iff.mp hc.not_ge) (half_pos hw.radius) M
  have hy' : ∀ᶠ z in 𝓝 x, y ∈ ball z (r/2) :=
    (continuousAt_const.dist continuousAt_id).eventually (gt_mem_nhds (mem_ball.mp hy))
  filter_upwards [ho.mem_nhds hx,ball_mem_nhds x (half_pos hw.radius),hy',
    eventually_ne_nhds he.symm,varying_center he ht] with z hz hz' hyz hne ht'
  have hv : Valid u z := ⟨D,ho,hz,hu,hd⟩
  exact lt_of_not_ge fun hcz ↦ ht'.not_ge ((hw.move hz').bound ho hu (hv.iff.mpr hcz)
    (ball_subset_closedBall hyz) hne.symm)

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
