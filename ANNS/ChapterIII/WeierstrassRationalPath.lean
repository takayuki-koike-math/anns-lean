module

public import ANNS.ChapterIII.WeierstrassInduction

/-! # ANNS III.2.55. Bounded real analytic interpolation

The squared products omitting one interpolation time give nonnegative
weights with a strictly positive sum. Normalizing them keeps the whole
curve in the open ball containing the prescribed values.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

theorem bounded_interpolation {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite I] {r : ℝ} (hr : 0 < r) {t : I → ℝ} (ht : Function.Injective t)
    {v : I → E} (hv : ∀ i, ‖v i‖ < r) :
    ∃ g : ℝ → E, (∀ s, AnalyticAt ℝ g s) ∧ (∀ s, ‖g s‖ < r) ∧ ∀ i, g (t i) = v i := by
  rcases isEmpty_or_nonempty I with h | h
  · exact ⟨fun _ => 0,fun _ => analyticAt_const,fun _ => by simpa only [norm_zero] using hr,
      fun i => (h.false i).elim⟩
  let _ := Fintype.ofFinite I
  let w (i : I) : ℝ → ℝ := ∏ j ∈ Finset.univ.erase i, fun s : ℝ => (s - t j) ^ 2
  let D := ∑ i, w i
  have total (s : ℝ) : D s = ∑ i, w i s := by simp only [D,Finset.sum_apply]
  have nonneg (i : I) (s : ℝ) : 0 ≤ w i s := by
    simp only [w,Finset.prod_apply]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _
  have pos (s : ℝ) : 0 < D s := by
    obtain ⟨i,hi⟩ : ∃ i, ∀ j, j ≠ i → s ≠ t j := by
      by_cases hs : ∃ i, s = t i
      · obtain ⟨i,rfl⟩ := hs
        exact ⟨i,fun j hj he => hj (ht he.symm)⟩
      exact ⟨Classical.choice h,fun j _ he => hs ⟨j,he⟩⟩
    rw [total]
    refine Finset.sum_pos' (fun j _ => nonneg j s) ⟨i,Finset.mem_univ _,?_⟩
    simp only [w,Finset.prod_apply]
    exact Finset.prod_pos fun j hj =>
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hi j (Finset.mem_erase.mp hj).1))
  have off (i j : I) (hj : j ≠ i) : w j (t i) = 0 := by
    simp only [w,Finset.prod_apply]
    exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj.symm,Finset.mem_univ i⟩) (by simp)
  have ha (i : I) (s : ℝ) : AnalyticAt ℝ (w i) s :=
    Finset.analyticAt_prod _ fun _ _ => (analyticAt_id.sub analyticAt_const).pow 2
  have hd (s : ℝ) : AnalyticAt ℝ D s := Finset.analyticAt_sum _ fun i _ => ha i s
  let F (i : I) (s : ℝ) := (w i s / D s) • v i
  refine ⟨∑ i, F i,?_,?_,?_⟩
  · intro s
    exact Finset.analyticAt_sum _ fun i _ =>
      ((ha i s).div (hd s) (pos s).ne').smul analyticAt_const
  · intro s
    have he : ∑ i, w i s / D s = 1 := by
      rw [← Finset.sum_div,← total,div_self (pos s).ne']
    have hb : (∑ i, (w i s / D s) • v i) ∈ Metric.ball (0 : E) r := by
      apply (convex_ball (0 : E) r).sum_mem
        (fun i _ => div_nonneg (nonneg i s) (pos s).le) he
      intro i _
      simpa only [Metric.mem_ball,dist_zero_right] using hv i
    simpa only [Finset.sum_apply,F,Metric.mem_ball,dist_zero_right] using hb
  intro i
  have he : D (t i) = w i (t i) := by
    rw [total]
    exact Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => off i j hj
  simp only [Finset.sum_apply,F]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [← he,div_self (pos _).ne',one_smul]
  intro j _ hj
  rw [off i j hj,zero_div,zero_smul]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
