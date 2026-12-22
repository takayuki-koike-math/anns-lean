module

public import ANNS.ChapterIII.RiemannMapSeparation

/-! # ANNS III.2.176. A nonconstant limit of univalent functions is univalent. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option maxRecDepth 5200

open Function Filter Set Metric
open scoped Topology Classical ComplexConjugate
namespace ANNS.ChapterIII.Uniformization

variable {z w a b : ℂ} {U V : Set ℂ} {f g : ℂ → ℂ} {r : ℝ}

theorem injective_limit (ho : IsOpen U) (hc : IsPreconnected U)
    {F : ℕ → ℂ → ℂ} (h : ∀ i,AnalyticOnNhd ℂ (F i) U)
    (hi : ∀ i,InjOn (F i) U) (hf : AnalyticOnNhd ℂ f U)
    (hn : ∀ c : ℂ,¬EqOn f (fun _ => c) U)
    (ht : TendstoLocallyUniformlyOn F f atTop U) : InjOn f U := by
  intro z hz w hw he
  by_contra hne
  obtain ⟨r,hr,hu,ε,hε,he'⟩ := separated ho hc hf hz (hn _) (isOpen_compl_singleton.mem_nhds hne)
  have hbu : closedBall z r ⊆ U := hu.trans inter_subset_left
  have t := (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mp ht _ hbu (isCompact_closedBall _ _)
  have hp : 0 < ε / 10 := by positivity
  obtain ⟨i,hs,hs'⟩ := ((Metric.tendstoUniformlyOn_iff.mp t _ hp).and
    ((ht.tendsto_at hw).eventually (ball_mem_nhds (f w) hp))).exists
  have hd : DiffContOnCl ℂ (F i) (ball z r) := by
    refine ⟨(h i).differentiableOn.mono (ball_subset_closedBall.trans hbu),
      (h i).continuousOn.mono ?_⟩
    rwa [closure_ball z hr.ne']
  have hz' := hs z (mem_closedBall_self hr.le)
  have hy (y : ℂ) (hys : y ∈ sphere z r) :
      ε / 2 ≤ ‖F i y - F i z‖ := by
    have hy' := hs y (sphere_subset_closedBall hys)
    have h₁ := dist_triangle (f y) (F i y) (f z)
    have h₂ := dist_triangle (F i y) (F i z) (f z)
    rw [dist_comm (F i z)] at h₂
    rw [← dist_eq_norm]
    have h₃ := he' y hys
    rw [← dist_eq_norm] at h₃
    linarith
  have hw' : F i w ∈ ball (F i z) (ε/2/2) := by
    rw [mem_ball]
    rw [← he] at hs'
    linarith [dist_triangle (F i w) (f z) (F i z)]
  obtain ⟨x,hx,heq⟩ := hd.ball_subset_image_closedBall hr hy (varies ho (hi i) hz) hw'
  exact (hu hx).2 (hi i (hbu hx) hw heq)

end ANNS.ChapterIII.Uniformization
