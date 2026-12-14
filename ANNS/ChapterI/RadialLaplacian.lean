module

public import ANNS.ChapterI.RadialPlane

/-! # The Laplacian of a smooth radial logarithm is four times the shell density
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
open scoped Topology ContDiff Laplacian
variable {U : Set ℂ} {u : ℂ → WithBot ℝ} {v : ℂ → ℝ} {c z w : ℂ} {r b R : ℝ}

namespace Radial
variable {a d t : ℝ}

def potential (a : ℝ) (c : ℂ) := L a ∘ sqr c
def shell (a : ℝ) (c : ℂ) := k a ∘ sqr c

theorem potential_smooth (ha : 0 < a) (c : ℂ) : ContDiff ℝ ∞ (potential a c) :=
  (L_smooth ha).comp (sqr_smooth c)

@[fun_prop] theorem shell_smooth (a : ℝ) (c : ℂ) : ContDiff ℝ ∞ (shell a c) :=
  (bump_smooth.comp ((sqr_smooth c).div_const a)).div_const a

theorem D_potential (ha : 0 < a) (c e : ℂ) :
    D e (potential a c) = (slope a ∘ sqr c) * ((2 : ℝ) • dot e c) := by
  funext z
  have h := (L_deriv ha (sqr c z)).comp_hasFDerivAt z
    (((sqr_smooth c).differentiable (by simp)) z).hasFDerivAt
  rw [D,potential,h.fderiv]
  change slope a (sqr c z) * D e (sqr c) z = _
  simp [D_sqr]

theorem DD_potential (ha : 0 < a) (c e z : ℂ) :
    D e (D e (potential a c)) z = 2 * slope a (sqr c z) * (e.re^2 + e.im^2) +
      4 * deriv (slope a) (sqr c z) * (dot e c z)^2 := by
  have h := (((slope_smooth ha).differentiable (by simp) (sqr c z)).hasDerivAt).comp_hasFDerivAt z
    (((sqr_smooth c).differentiable (by simp)) z).hasFDerivAt
  have hh := h.mul ((dot_deriv e c z).const_mul 2)
  rw [D_potential ha]
  change D e ((slope a ∘ sqr c) * fun y ↦ 2 * dot e c y) z = _
  have eq : fderiv ℝ (sqr c) z e = 2 * dot e c z := D_sqr e c z
  rw [D,hh.fderiv]
  simp [eq]
  ring

theorem lap_potential (ha : 0 < a) (c z : ℂ) :
    Δ (potential a c) z = 4 * shell a c z := by
  have h := (hasDerivAt_id' (sqr c z)).mul
    (((slope_smooth ha).differentiable (by simp) (sqr c z)).hasDerivAt)
  have he := (scale_deriv a (sqr c z)).unique h
  change k a (sqr c z) = 1 * slope a (sqr c z) + sqr c z * deriv (slope a) (sqr c z) at he
  rw [lap_at (potential_smooth ha c).contDiffAt,DD_potential ha,DD_potential ha,shell,
    Function.comp_apply,he]
  simp only [dot,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,sqr_eq]
  ring

theorem shell_nonneg (ha : 0 < a) (c z : ℂ) : 0 ≤ shell a c z :=
  div_nonneg (bump_nonneg _) ha.le

theorem shell_zero (ha : 0 < a) (h : 2*a < sqr c z) : shell a c z = 0 := by
  rw [shell,Function.comp_apply,k,bump_zero ((lt_div_iff₀ ha).mpr h),zero_div]

theorem shell_support (ha : 0 < a) (c : ℂ) :
    tsupport (shell a c) ⊆ closedBall c (√(2*a)) := by
  refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
  rw [mem_closedBall_iff_norm,le_sqrt (norm_nonneg _) (by positivity)]
  exact le_of_not_gt (fun e ↦ hz (shell_zero ha e))

theorem shell_compact (ha : 0 < a) (c : ℂ) : HasCompactSupport (shell a c) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) (shell_support ha c)

end Radial

end ANNS.OneVariable
