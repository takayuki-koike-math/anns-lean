module

public import ANNS.ChapterI.RegularizedMax

/-! # ANNS III.2.185. A logarithmic cutoff and the smooth regularized maximum -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 220000

open TopologicalSpace
open scoped Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion

open Set Filter
open scoped Topology ContDiff
open ANNS.RegularizedMax
variable (M : Kernel 1) {r a t δ : ℝ}

/-- The same regularized maximum both cuts off a pole and removes it.
    Unlike the logarithm, its upper part extends smoothly at t = 0. -/
def threshold (r : ℝ) := Real.log (r / 2) - 3

def upperLog (r t : ℝ) :=
  if 0 < t then M.regularized (Real.log t, threshold r) else threshold r

theorem upper_small (r : ℝ) (h : t < Real.exp (threshold r - 3)) :
    upperLog M r t = threshold r := by
  unfold upperLog
  split
  next e =>
    apply M.regularized_eq_snd (s := (Real.log t, threshold r))
    have u := (Real.log_lt_iff_lt_exp e).mpr h
    dsimp
    linarith
  next => rfl

theorem upper_far (d : 0 < r) (e : r / 2 ≤ t) : upperLog M r t = Real.log t := by
  have a := half_pos d
  rw [upperLog,ite_eq_left (a.trans_le e)]
  apply M.regularized_eq_fst (s := (Real.log t, threshold r))
  have u := Real.log_le_log a e
  dsimp [threshold]
  linarith

theorem upper_smooth (r : ℝ) : ContDiff ℝ ∞ (upperLog M r) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases h : 0 < t
  · have u : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.log t,threshold r)) t :=
      (contDiffAt_id.log h.ne').prodMk contDiffAt_const
    apply (M.contDiff_regularized.contDiffAt.comp t u).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with s hs
    exact ite_eq_left hs
  apply (contDiffAt_const (c := threshold r)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds ((not_lt.mp h).trans_lt (Real.exp_pos (threshold r - 3)))] with s hs
  exact upper_small M r hs

/-- On the punctured patch this adds a logarithmic pole to the given
    function a. The correction vanishes identically for t ≥ r/2. -/
def pole (r δ a t : ℝ) := a - δ * upperLog M r t + δ * Real.log t

def rounded (r δ a t : ℝ) :=
  if 0 < t then M.regularized (pole M r δ a t,t) else t

theorem rounded_ge (r δ a t : ℝ) : t ≤ rounded M r δ a t := by
  unfold rounded
  split
  · exact (le_max_right (pole M r δ a t) t).trans (M.max_le_regularized (pole M r δ a t,t))
  exact le_rfl

theorem rounded_zero (r δ a : ℝ) (u : 0 ≤ t) : rounded M r δ a t = 0 ↔ t = 0 := by
  refine ⟨fun h => le_antisymm ((rounded_ge M r δ a t).trans_eq h) u,?_⟩
  rintro rfl
  simp [rounded]

theorem unchanged (d : 0 < r) (i : r ≤ 1) (h : r / 2 ≤ t) (b : t ≤ r) (v : 5 ≤ a)
    (δ : ℝ) : rounded M r δ a t = a := by
  rw [rounded,ite_eq_left ((half_pos d).trans_le h),pole,upper_far M d h,sub_add_cancel]
  apply M.regularized_eq_fst (s := (a,t))
  dsimp
  linarith

/-- For bounded a and sufficiently small t the function is exactly t,
    with a threshold independent of the point on the patch. -/
theorem rounded_near (r B : ℝ) (d : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a ≤ B, ∀ t < ε, rounded M r δ a t = t := by
  let c := threshold r
  let l := (-3 - B + δ * c) / δ
  refine ⟨min (Real.exp (c - 3)) (Real.exp l),lt_min (Real.exp_pos _) (Real.exp_pos _),?_⟩
  intro a ha t ht
  unfold rounded
  split
  next e =>
    apply M.regularized_eq_snd (s := (pole M r δ a t,t))
    have w := (Real.log_lt_iff_lt_exp e).mpr (lt_min_iff.mp ht).2
    have m := (lt_div_iff₀ d).mp w
    dsimp [pole]
    rw [upper_small M r (lt_min_iff.mp ht).1]
    dsimp [c] at m
    linarith
  next => rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E} {f g : E → ℝ}
    {l : ℕ∞ω}

theorem at_zero {X : Type} [TopologicalSpace X] {z : X} {f g : X → ℝ} (r : ℝ) (d : 0 < δ) (a : ContinuousAt f z)
    (b : ContinuousAt g z) (e : g z = 0) :
    (fun y => rounded M r δ (f y) (g y)) =ᶠ[𝓝 z] g := by
  obtain ⟨ε,p,h⟩ := rounded_near M r (f z + 1) d
  filter_upwards [a.eventually (gt_mem_nhds (lt_add_one _)),
    b.eventually (gt_mem_nhds (e.trans_lt p))] with y hy u
  exact h (f y) hy.le (g y) u

theorem rounded_smooth (r : ℝ) (d : 0 < δ) (a : ContDiffAt ℝ l f z)
    (b : ContDiffAt ℝ l g z) (e : 0 ≤ g z) (m : l ≤ ∞) :
    ContDiffAt ℝ l (fun y => rounded M r δ (f y) (g y)) z := by
  rcases e.eq_or_lt with t|t
  · exact b.congr_of_eventuallyEq (at_zero M r d a.continuousAt b.continuousAt t.symm)
  have u : ContDiffAt ℝ l (fun y => pole M r δ (f y) (g y)) z :=
    (a.sub (contDiffAt_const.mul (((upper_smooth M r).contDiffAt.of_le m).comp z b))).add
      (contDiffAt_const.mul (b.log t.ne'))
  apply ((M.contDiff_regularized.contDiffAt.of_le m).comp z (u.prodMk b)).congr_of_eventuallyEq
  filter_upwards [b.continuousAt.eventually (lt_mem_nhds t)] with y hy
  exact ite_eq_left hy

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Exhaustion
