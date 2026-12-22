module

public import ANNS.ChapterIII.DirichletParts

/-! # ANNS III.2.176. A smooth separated density of positive mass inside any disk. -/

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

open MeasureTheory Complex
open scoped ContDiff ENNReal

namespace Planar

variable {u v : ℂ → ℝ} {h : ℝ → ℝ}

/-- Two bounded nonnegative factors and their one-variable primitives. -/
structure Probe where
  z : ℂ
  r : ℝ
  pos : 0 < r

namespace Probe

variable (Q : Probe)

def bump (a : ℝ) : ContDiffBump a := ⟨Q.r/4,Q.r/2,by linarith [Q.pos],by linarith [Q.pos]⟩

abbrev ψ : ℝ → ℝ := Q.bump Q.z.re
abbrev φ : ℝ → ℝ := Q.bump Q.z.im

theorem weight (c d : ℝ) : Q.ψ c * Q.φ d ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (Q.bump _).nonneg (Q.bump _).nonneg,
    (mul_le_of_le_one_left (Q.bump _).nonneg (Q.bump _).le_one).trans (Q.bump _).le_one⟩

def q (w : ℂ) := Q.ψ w.re * Q.φ w.im

theorem smooth : ContDiff ℝ ∞ Q.q :=
  ((Q.bump _).contDiff.comp reCLM.contDiff).mul ((Q.bump _).contDiff.comp imCLM.contDiff)

theorem supp : support Q.q ⊆ closedBall Q.z Q.r := by
  intro w hw
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp (show Q.ψ w.re * Q.φ w.im ≠ 0 from hw)
  have h (a b : ℝ) (he : Q.bump b a ≠ 0) : |a - b| < Q.r/2 := by
    have hh : a ∈ support (⇑(Q.bump b)) := he
    rwa [ContDiffBump.support_eq,mem_ball,Real.dist_eq] at hh
  rw [mem_closedBall,dist_eq_norm]
  apply le_trans (norm_le_abs_re_add_abs_im _)
  simp only [sub_re,sub_im]
  linarith [h _ _ h₁,h _ _ h₂]

theorem integrable : Integrable Q.q := by
  apply Q.smooth.continuous.integrable_of_hasCompactSupport
  exact (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal Q.supp isClosed_closedBall)

theorem positive : 0 < ∫ w, Q.q w := by
  apply integral_pos_of_integrable_nonneg_ne_zero (x:=Q.z) Q.smooth.continuous Q.integrable
    (fun w => (Q.weight w.re w.im).1)
  unfold q ψ φ
  rw [(Q.bump Q.z.re).eventuallyEq_one.eq_of_nhds,(Q.bump Q.z.im).eventuallyEq_one.eq_of_nhds]
  simp

def primitive (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, g x

theorem primitive_diff (hc : Continuous h) (t : ℝ) : HasDerivAt (primitive h) (h t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

theorem primitive_smooth (hc : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (primitive h) := by
  have hd := primitive_diff hc.continuous
  rw [contDiff_infty_iff_deriv]
  exact ⟨fun t => (hd t).differentiableAt,(funext fun t => (hd t).deriv).symm ▸ hc⟩

abbrev G := primitive Q.ψ
abbrev J := primitive Q.φ

theorem smooth_G : ContDiff ℝ ∞ Q.G := primitive_smooth (Q.bump _).contDiff
theorem smooth_J : ContDiff ℝ ∞ Q.J := primitive_smooth (Q.bump _).contDiff

theorem dG (t : ℝ) : HasDerivAt Q.G (Q.ψ t) t := primitive_diff (Q.bump _).continuous t
theorem dJ (t : ℝ) : HasDerivAt Q.J (Q.φ t) t := primitive_diff (Q.bump _).continuous t

end Probe

end Planar

end ANNS.ChapterIII.Uniformization
