module

public import ANNS.ChapterIII.WeierstrassPatchRules

/-! # ANNS III.2.55. Extending a real analytic germ by a cutoff

Two affine functions in each coordinate give a cutoff after truncation to
the unit interval. Their product equals one on a smaller ball and vanishes
outside a closed ball contained in the neighborhood of analyticity.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

open Filter Metric Topology
open scoped Classical
namespace ANNS.ChapterIII.Triangulations.WeierstrassLift

theorem Patch.prod {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset I) {f : I → E → ℝ} (h : ∀ i ∈ s, Patch (f i)) :
    Patch (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Patch.const 1
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem patch_extension {k : ℕ} {f : Base k → ℝ} {x : Base k} (hf : AnalyticAt ℝ f x) :
    ∃ g : Base k → ℝ, Patch g ∧ ∀ᶠ y in 𝓝 x, g y = f y := by
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  have h4 : 0 < r / 4 := by linarith
  have h2 : 0 < r / 2 := by linarith
  let A (i : Fin k) (y : Base k) := (r / 2 - (y i - x i)) / (r / 4)
  let B (i : Fin k) (y : Base k) := (r / 2 + (y i - x i)) / (r / 4)
  let u (i : Fin k) (y : Base k) := max 0 (min 1 (min (A i y) (B i y)))
  let g (y : Base k) := ∏ i, u i y
  have hg : Patch g := by
    apply Patch.prod Finset.univ (f := u)
    intro i _
    have hd (y : Base k) : AnalyticAt ℝ (fun z : Base k => z i - x i) y :=
      ((ContinuousLinearMap.proj i : Base k →L[ℝ] ℝ).analyticAt y).sub analyticAt_const
    have ha : Patch (A i) := Patch.analytic fun y =>
      (analyticAt_const.sub (hd y)).div analyticAt_const h4.ne'
    have hb : Patch (B i) := Patch.analytic fun y =>
      (analyticAt_const.add (hd y)).div analyticAt_const h4.ne'
    exact (Patch.const 0).max ((Patch.const 1).min (ha.min hb))
  have off (y : Base k) (hy : y ∉ closedBall x (r / 2)) : g y = 0 := by
    rw [mem_closedBall,dist_eq_norm,pi_norm_le_iff_of_nonneg h2.le] at hy
    obtain ⟨i,hi⟩ := not_forall.mp hy
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_le] at hi
    have h : min (A i y) (B i y) ≤ 0 := by
      by_cases he : y i - x i ≤ r / 2
      · have hn : ¬ -(r / 2) ≤ y i - x i := fun hl => hi ⟨hl,he⟩
        apply (min_le_right _ _).trans
        unfold B
        rw [div_le_iff₀ h4]
        linarith
      apply (min_le_left _ _).trans
      unfold A
      rw [div_le_iff₀ h4]
      linarith
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    exact max_eq_left ((min_le_right _ _).trans h)
  refine ⟨fun y => f y * g y,Patch.localize (f := f) hg ?_,?_⟩
  · intro y
    by_cases hy : y ∈ ball x r
    · exact Or.inl (hball hy)
    have hn : y ∉ closedBall x (r / 2) := fun he =>
      hy (mem_ball.mpr ((mem_closedBall.mp he).trans_lt (by linarith)))
    right
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hn] with z hz
    exact off z hz
  filter_upwards [ball_mem_nhds x h4] with y hy
  rw [mem_ball,dist_eq_norm,pi_norm_lt_iff h4] at hy
  have he : g y = 1 := by
    apply Finset.prod_eq_one
    intro i _
    have hi := hy i
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt] at hi
    have ha : 1 ≤ A i y := by
      unfold A
      rw [le_div_iff₀ h4]
      linarith [hi.2]
    have hb : 1 ≤ B i y := by
      unfold B
      rw [le_div_iff₀ h4]
      linarith [hi.1]
    exact (congrArg (max (0 : ℝ)) (min_eq_left (le_min ha hb))).trans (max_eq_right zero_le_one)
  rw [he,mul_one]

end ANNS.ChapterIII.Triangulations.WeierstrassLift
