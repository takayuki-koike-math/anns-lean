module

public import ANNS.ChapterIII.RealSubmean
public import ANNS.ChapterI.ShellComparison
public import ANNS.ChapterIII.PshAffineLines

/-! # ANNS §2.10. A comparison test for continuous subharmonic functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1680000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.Cartan.Comparison

open ANNS.OneVariable InnerProductSpace MeasureTheory Metric Filter Set Real
open Plurisubharmonic
open scoped Topology ComplexConjugate ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → ℝ} {g : ℂ → ℂ} {z x : ℂ} {r ε : ℝ}

/-- A real part cannot touch u from above with a positive quadratic gap. -/
def NoTouch (u : ℂ → ℝ) (x : ℂ) : Prop :=
  ∀ (g : ℂ → ℂ), AnalyticAt ℂ g x → ∀ ε : ℝ, 0 < ε →
    ¬∀ᶠ y in 𝓝 x, u y + (g y).re + ε * ‖y-x‖^2 ≤ u x + (g x).re

theorem NoTouch.maximum (t : NoTouch u x) (a : AnalyticAt ℂ g x) (e : 0 < ε) :
    ¬IsLocalMax (fun y => u y - (g y).re + ε * ‖y‖^2) x := by
  intro h
  let k := fun y : ℂ => -g y + (ε:ℂ) * (2 * (y * conj x))
  have b : AnalyticAt ℂ k x :=
    a.neg.add (analyticAt_const.mul (analyticAt_const.mul (analyticAt_id.mul analyticAt_const)))
  refine t k b ε e ?_
  have d (y : ℂ) : (k y).re + ε * ‖y-x‖^2 = -(g y).re + ε * ‖y‖^2 + ε * ‖x‖^2 := by
    simp only [k,Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,two_mul,
      Complex.sq_norm,Complex.normSq_sub]
    ring
  have dx := d x
  rw [sub_self,norm_zero] at dx
  filter_upwards [show ∀ᶠ y in 𝓝 x,
    u y - (g y).re + ε * ‖y‖^2 ≤ u x - (g x).re + ε * ‖x‖^2 from h] with y hy
  linarith [d y]

theorem mean_zero (hr : 0 < r) (k : ContinuousOn u (closedBall 0 r))
    (h : ∀ x ∈ ball (0 : ℂ) r, NoTouch u x) :
    u 0 ≤ circleAverage u 0 r := by
  have a : ContinuousOn u (sphere 0 r) := k.mono sphere_subset_closedBall
  let v := poisson u r
  have l : UpperSemicontinuousOn (u + -v) (closedBall 0 r) :=
    k.upperSemicontinuousOn.add (poisson_lower a hr)
  have t : CircleIntegrable u 0 r :=
    (show ContinuousOn u (sphere 0 |r|) by rwa [abs_of_pos hr]).circleIntegrable'
  obtain ⟨g,p,b⟩ := (poisson_harmonic t).exists_analyticOnNhd_ball_re_eq
  have w (ε : ℝ) (he : 0 < ε) : u 0 - v 0 ≤ ε * r^2 := by
    let m := fun y : ℂ => ε * ‖y‖^2
    have c : Continuous m := by unfold m; fun_prop
    obtain ⟨x,hx,z⟩ := (l.add c.continuousOn.upperSemicontinuousOn).exists_isMaxOn
      ⟨0,mem_closedBall_self hr.le⟩ (isCompact_closedBall _ _)
    rcases (mem_closedBall.mp hx).eq_or_lt with j|j
    · have e : x ∈ sphere (0 : ℂ) r := mem_sphere.mpr j
      have i := z (mem_closedBall_self hr.le)
      simpa [v,m,poisson_sphere u e,mem_sphere_zero_iff_norm.mp e,sub_eq_add_neg] using i
    · have d : x ∈ ball (0 : ℂ) r := j
      have q := isOpen_ball.mem_nhds d
      apply False.elim
      refine (h x d).maximum (p x d) he ((z.isLocalMax (mem_of_superset q
        ball_subset_closedBall)).congr ?_)
      filter_upwards [q] with y hy
      simp only [Pi.add_apply,Pi.neg_apply,m,v,b hy,sub_eq_add_neg]
  rw [← ANNS.OneVariable.Radial.poisson_zero _ hr,← sub_nonpos]
  have c : Tendsto (fun ε : ℝ => ε * r^2) (𝓝[>] 0) (𝓝 (0 * r^2)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  simpa using ge_of_tendsto c (eventually_mem_nhdsWithin.mono w)

end ANNS.ChapterIII.Cartan.Comparison

