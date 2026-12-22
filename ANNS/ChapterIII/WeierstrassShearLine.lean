module

public import ANNS.ChapterIII.WeierstrassInduction

/-! # ANNS III.2.55. Nonzero germs on a sheared vertical line

One nonzero sample on an analytic graph rules out a zero germ at any
other height in the interval. A nonzero germ in the ambient ball supplies
a sample arbitrarily close to any of the indicated vertical lines.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open Filter Metric Topology
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

variable {k : ℕ} {p : Space k} {r ε : ℝ} {f : Space k → ℝ} {g : ℝ → Base k} {u : Base k}

theorem shear_line (hr : 0 < r) (he : 0 < ε) (he' : ε < r)
    (hf : AnalyticOnNhd ℝ f (ball p (4*r))) (hg : ∀ t, AnalyticAt ℝ g t)
    (hb : ∀ t, ‖g t‖ < ε) (hu : dist u p.1 < 2*r)
    (hn : ∃ s : ℝ, dist s p.2 < r ∧ f (u + g s,s) ≠ 0)
    (t : ℝ) (ht : dist t p.2 < r) :
    ¬ ∀ᶠ w in 𝓝 (0 : ℝ), f (u + g (t+w),t+w) = 0 := by
  intro hz
  obtain ⟨s,hs,hn⟩ := hn
  let L (w : ℝ) : Space k := (u + g w,w)
  have ha : AnalyticOnNhd ℝ (fun w => f (L w)) (ball p.2 r) := by
    intro w hw
    have hm : L w ∈ ball p (4*r) := by
      rw [mem_ball,Prod.dist_eq,max_lt_iff]
      constructor
      · change dist (u + g w) p.1 < 4*r
        refine (dist_triangle _ u _).trans_lt ?_
        rw [show dist (u + g w) u = ‖g w‖ by rw [dist_eq_norm,add_sub_cancel_left]]
        exact (add_lt_add (hb w) hu).trans (by linarith only [he,he'])
      exact (mem_ball.mp hw).trans (by linarith only [hr])
    have hl : AnalyticAt ℝ L w := (analyticAt_const.add (hg w)).prod analyticAt_id
    exact (hf _ hm).comp_of_eq hl rfl
  have heq : (fun w => f (L w)) =ᶠ[𝓝 t] (fun _ => 0) := by
    have hc : Continuous (fun w : ℝ => w - t) := continuous_id.sub continuous_const
    have hd : Tendsto (fun w : ℝ => w - t) (𝓝 t) (𝓝 0) := by
      simpa only [sub_self] using hc.tendsto t
    filter_upwards [hd.eventually hz] with w hw
    simpa only [L,show t + (w - t) = w by rw [add_comm,sub_add_cancel]] using hw
  exact hn (ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected (mem_ball.mpr ht) heq (mem_ball.mpr hs))

theorem sample_exists (hr : 0 < r) (he : 0 < ε) (he' : ε < r)
    (hf : AnalyticOnNhd ℝ f (ball p (4*r))) (hn : ¬ ∀ᶠ q in 𝓝 p, f q = 0)
    (hu : dist u p.1 ≤ 2*r) :
    ∃ (s : ℝ) (v : Base k), dist s p.2 < r ∧ ‖v‖ < ε ∧ f (u+v,s) ≠ 0 := by
  by_contra h
  have heq : f =ᶠ[𝓝 ((u,p.2) : Space k)] (fun _ => 0) := by
    filter_upwards [ball_mem_nhds ((u,p.2) : Space k) he] with q hq
    rw [mem_ball,Prod.dist_eq,max_lt_iff] at hq
    have hd : ‖q.1 - u‖ < ε := by
      rw [← dist_eq_norm]
      exact hq.1
    by_contra hz
    apply h
    refine ⟨q.2,q.1 - u,hq.2.trans he',hd,?_⟩
    rw [show u + (q.1 - u) = q.1 by rw [add_comm,sub_add_cancel]]
    exact hz
  have hm : (u,p.2) ∈ ball p (4*r) := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    exact ⟨hu.trans_lt (by linarith),by rw [dist_self]; positivity⟩
  have eq := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected hm heq
  apply hn
  filter_upwards [ball_mem_nhds p (show 0 < 4*r by positivity)] with q hq
  exact eq hq

end ANNS.ChapterIII.Triangulations.WeierstrassLift
