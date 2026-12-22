module

public import ANNSUedaBridge.HermanGermGauss

/-! # ANNS III.3.11. A bounded lift on a wide strip has a regular real derivative. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
open CircleKAM CircleDeg1Lift Renormalization
variable {D θ α : ℝ} {ι : ℝ ≃o ℝ} {n : ℕ}
theorem BoundedLift.signal (a : BoundedLift T F θ r) :
    Signal (motion F θ) r 1 := by
  refine ⟨a.pos,fun z hz => (a.hol z hz).sub (analyticAt_id.add analyticAt_const),?_,a.bound⟩
  intro z hz
  rw [motion,lift_period a.pos.le a.hol _ a.real z hz,motion]
  abel

theorem BoundedLift.tangent (a : BoundedLift T F θ r) (p : 2 ≤ r) (x : ℝ) :
    0 < deriv (T:CircleDeg1Lift) x := by
  have v := a.signal.cauchy (show (0:ℝ) < 2 by norm_num) (real_mem (sub_nonneg.mpr p) x)
  have u := (a.hol _ (real_mem a.pos.le x)).differentiableAt.hasDerivAt
  have j : deriv (motion F θ) x = deriv F x - 1 :=
    (u.sub ((hasDerivAt_id' _).add_const (θ:ℂ))).deriv
  rw [j] at v
  have t := (abs_le.mp ((abs_re_le_norm _).trans v)).1
  rw [sub_re,one_re] at t
  have w := u.real_of_complex.deriv
  simp only [a.real,ofReal_re] at w
  rw [w]
  linarith
end Herman
end
end ANNS.ChapterIII.Dynamics
