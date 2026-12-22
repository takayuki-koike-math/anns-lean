module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.Complex.OpenMapping
public import Mathlib.Analysis.Complex.RemovableSingularity

/-! # ANNS III.2.176. Disk involutions and normalization. -/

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

def unit : Set ℂ := ball 0 1

theorem inside : z ∈ unit ↔ ‖z‖ < 1 := mem_ball_zero_iff

theorem center : (0 : ℂ) ∈ unit := inside.mpr (by simp)

def flip (a z : ℂ) := (a-z) / (1-conj a*z)

theorem flip_self (a : ℂ) : flip a a = 0 := by simp [flip]

theorem flip_zero (a : ℂ) : flip a 0 = a := by simp [flip]

theorem denominator (ha : a ∈ unit) (hz : z ∈ unit) : 1-conj a*z ≠ 0 := by
  apply sub_ne_zero.mpr
  intro e
  have h := congrArg norm e
  rw [norm_one,norm_mul,RCLike.norm_conj] at h
  nlinarith [inside.mp ha, mul_nonneg (norm_nonneg a) (sub_nonneg.mpr (inside.mp hz).le)]

theorem flip_lt (ha : a ∈ unit) (hz : z ∈ unit) : ‖a-z‖ < ‖1-conj a*z‖ := by
  have h : ‖1-conj a*z‖^2 - ‖a-z‖^2 = (1-‖a‖^2)*(1-‖z‖^2) := by
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,map_one,map_mul,
      Complex.normSq_conj,one_mul,Complex.conj_re,
      Complex.mul_re,Complex.conj_im]
    ring
  have hp : 0 < (1-‖a‖^2)*(1-‖z‖^2) :=
    mul_pos (by nlinarith [inside.mp ha,norm_nonneg a]) (by nlinarith [inside.mp hz,norm_nonneg z])
  nlinarith [norm_nonneg (1-conj a*z),norm_nonneg (a-z)]

theorem flip_mem (ha : a ∈ unit) (hz : z ∈ unit) : flip a z ∈ unit := by
  rw [inside,flip,norm_div,div_lt_one (norm_pos_iff.mpr (denominator ha hz))]
  exact flip_lt ha hz

theorem flip_flip (ha : a ∈ unit) (hz : z ∈ unit) : flip a (flip a z) = z := by
  apply (div_eq_iff (denominator ha (flip_mem ha hz))).mpr
  have h := denominator ha hz
  unfold flip
  linear_combination -(div_mul_cancel₀ (a-z) h)

theorem flip_inj (ha : a ∈ unit) : InjOn (flip a) unit := by
  intro x hx y hy e
  exact (flip_flip ha hx).symm.trans ((congrArg _ e).trans (flip_flip ha hy))

theorem flip_analytic (ha : a ∈ unit) : AnalyticOnNhd ℂ (flip a) unit :=
  fun _ hx => (analyticAt_const.sub analyticAt_id).div
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)) (denominator ha hx)

end ANNS.ChapterIII.Uniformization
