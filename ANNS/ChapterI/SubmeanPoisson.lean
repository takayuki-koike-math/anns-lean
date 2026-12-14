module

public import ANNS.ChapterI.SubmeanMaximum

/-! # The Poisson extension and lower barriers at boundary points
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000
open Set Function Topology Filter
open scoped Classical

namespace ANNS.OneVariable

open InnerProductSpace MeasureTheory Real Metric
open scoped Topology
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

open scoped ComplexConjugate

theorem kernel_cont (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c |R|) :=
  continuousOn_poissonKernel_sphere (by
    rw [abs_of_pos (pos_of_mem_ball hw)]
    exact ne_of_lt (mem_ball.mp hw))

theorem kernel_pos (hw : w ∈ ball c R) (hz : z ∈ sphere c R) :
    0 < poissonKernel c w z := by
  have h := mem_sphere_iff_norm.mp hz
  have k := mem_ball_iff_norm.mp hw
  have hn : z - c - (w - c) ≠ 0 := by
    intro e
    rw [← sub_eq_zero.mp e,h] at k
    exact lt_irrefl _ k
  rw [poissonKernel_def]
  exact div_pos (sub_pos.mpr (pow_lt_pow_left₀ (k.trans_eq h.symm) (norm_nonneg _) (show (2 : ℕ) ≠ 0 by decide)))
    (sq_pos_of_pos (norm_pos_iff.mpr hn))

def poisson (v : ℂ → ℝ) (R : ℝ) (z : ℂ) :=
  if z ∈ ball (0 : ℂ) R then circleAverage (poissonKernel 0 z • v) 0 R else v z

theorem poisson_sphere (v : ℂ → ℝ) (hz : z ∈ sphere (0 : ℂ) R) : poisson v R z = v z :=
  ite_eq_right (not_lt_of_ge (mem_sphere.mp hz).ge)

theorem poisson_harmonic (hv : CircleIntegrable v 0 R) :
    HarmonicOnNhd (poisson v R) (ball 0 R) := by
  have hc : CircleIntegrable (fun z ↦ (v z : ℂ)) 0 R := by
    simp only [CircleIntegrable,intervalIntegrable_iff] at hv ⊢
    exact Complex.ofRealCLM.integrable_comp hv
  have hoff (z : ℂ) (hz : z ∈ ball (0 : ℂ) R) : z ∉ sphere (0 : ℂ) |R| := by
    rw [abs_of_pos (pos_of_mem_ball hz)]
    exact ne_of_lt (mem_ball.mp hz)
  intro x hx
  have h := (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hc x (hoff x hx)).harmonicAt_re
  refine (harmonicAt_congr_nhds ?_).mp h
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  simp only [poisson,ite_eq_left hy,re_circleAverage_herglotzRieszKernel_smul hv (hoff y hy),
    poissonKernel_eq_re_herglotzRieszKernel]

theorem poisson_dominates {f : ℂ → ℝ} (hv : CircleIntegrable v 0 R)
    (hf : HarmonicOnNhd f (closedBall 0 R)) (h : ∀ y ∈ sphere (0 : ℂ) R,f y ≤ v y)
    (hz : z ∈ closedBall (0 : ℂ) R) : f z ≤ poisson v R z := by
  rcases (mem_closedBall.mp hz).eq_or_lt with e|e
  · rw [poisson_sphere v (mem_sphere.mpr e)]
    exact h z e
  have hi : z ∈ ball (0 : ℂ) R := e
  have hc := kernel_cont hi
  have hs : CircleIntegrable f 0 R :=
    (hf.continuousOn.mono (by rw [abs_of_pos (pos_of_mem_ball hi)];exact sphere_subset_closedBall)).circleIntegrable'
  rw [poisson,ite_eq_left hi,← hf.circleAverage_poissonKernel_smul hi]
  apply circleAverage_mono (hs.continuousOn_smul hc) (hv.continuousOn_smul hc)
  rw [abs_of_pos (pos_of_mem_ball hi)]
  exact fun y hy ↦ mul_le_mul_of_nonneg_left (h y hy) (kernel_pos hi hy).le

/-- On a circle the squared distance to a boundary point is affine in the coordinates. -/
theorem lower_barrier (hv : ContinuousOn v (sphere 0 R)) (hz : z ∈ sphere (0 : ℂ) R)
    (t : ℝ) (ht : t < v z) :
    ∃ f : ℂ → ℝ, HarmonicOnNhd f (closedBall 0 R) ∧ t < f z ∧ ∀ y ∈ sphere (0 : ℂ) R,f y ≤ v y := by
  obtain ⟨a,ha,ha'⟩ := exists_between ht
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhdsWithin_iff.mp ((hv z hz).eventually (lt_mem_nhds ha'))
  obtain ⟨b,hb⟩ := (isCompact_sphere (0 : ℂ) R).bddBelow_image hv
  let C := |a-b| / δ^2
  have hC : 0 ≤ C := by unfold C;positivity
  let F := fun w : ℂ ↦ (a : ℂ) - (C : ℂ) * ((2 * R^2 : ℝ) - 2 * (w * conj z))
  have h (y : ℂ) (hy : y ∈ sphere (0 : ℂ) R) :
      (F y).re = a - C * dist y z ^ 2 := by
    have e : Complex.normSq y = R^2 := by rw [← Complex.sq_norm,mem_sphere_zero_iff_norm.mp hy]
    have e' : Complex.normSq z = R^2 := by rw [← Complex.sq_norm,mem_sphere_zero_iff_norm.mp hz]
    rw [dist_eq_norm,Complex.sq_norm,Complex.normSq_sub,e,e']
    simp only [F,Complex.sub_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,two_mul,Complex.add_re]
  refine ⟨fun w ↦ (F w).re,fun w _ ↦ (show AnalyticAt ℂ F w by unfold F;fun_prop).harmonicAt_re,
    by simpa [h z hz] using ha,?_⟩
  intro y hy
  change (F y).re ≤ v y
  rw [h y hy]
  rcases lt_or_ge (dist y z) δ with e|e
  · exact (sub_le_self a (mul_nonneg hC (sq_nonneg _))).trans
      (le_of_lt (show a < v y from hd ⟨e,hy⟩))
  · have H := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le e 2) hC
    rw [show C * δ^2 = |a-b| from div_mul_cancel₀ _ (by positivity)] at H
    linarith [le_abs_self (a-b),show b ≤ v y from hb (mem_image_of_mem _ hy)]

theorem poisson_lower (hv : ContinuousOn v (sphere 0 R)) (hR : 0 < R) :
    UpperSemicontinuousOn (-(poisson v R)) (closedBall 0 R) := by
  have hi : CircleIntegrable v 0 R := (show ContinuousOn v (sphere 0 |R|) by
    rwa [abs_of_pos hR]).circleIntegrable'
  intro x hx
  rcases (mem_closedBall.mp hx).eq_or_lt with he|he
  · intro a ha
    have hx' : x ∈ sphere (0 : ℂ) R := he
    rw [Pi.neg_apply,poisson_sphere _ hx'] at ha
    obtain ⟨f,hf,hxv,h⟩ := lower_barrier hv hx' (-a) (neg_lt.mp ha)
    filter_upwards [(hf.continuousOn x hx).eventually (lt_mem_nhds hxv),
      self_mem_nhdsWithin] with y hy hy'
    exact neg_lt.mp (lt_of_lt_of_le hy (poisson_dominates hi hf h hy'))
  · have hv' := ((poisson_harmonic hi) x he).1.continuousAt.neg
    exact hv'.continuousWithinAt.upperSemicontinuousWithinAt

end ANNS.OneVariable
