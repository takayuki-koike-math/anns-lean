module

public import ANNSUedaBridge.WeldingChartSeparation

/-! # ANNS III.3.11. A quadratic remainder for a real smooth chart with identity jet. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

open Complex (I)
variable {φ ψ : ℝ → ℂ} {n m₁ : ℕ}

theorem identity_remainder (a : ContDiffAt ℝ ∞ G 0) (b : G 0 = 0) (h : HasDerivAt G 1 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:ℂ), ‖G z - z‖ ≤ C * ‖z‖^2 := by
  have u : ContDiffAt ℝ 1 (fderiv ℝ G) 0 := a.fderiv_right (by simp)
  obtain ⟨K,U,hU,hk⟩ := u.exists_lipschitzOnWith
  have v : ∀ᶠ y in 𝓝 (0:ℂ), DifferentiableAt ℝ G y :=
    ((a.of_le (m:=1) (by simp)).eventually (by simp)).mono fun _ i =>
      i.differentiableAt one_ne_zero
  obtain ⟨r,hr,e⟩ := Metric.mem_nhds_iff.mp (inter_mem hU v)
  refine ⟨K+1,by positivity,?_⟩
  filter_upwards [ball_mem_nhds (0:ℂ) hr] with z hz
  let V := closedBall (0:ℂ) ‖z‖
  have c : V ⊆ ball (0:ℂ) r := closedBall_subset_ball (mem_ball_zero_iff.mp hz)
  have l : ∀ y ∈ V, ‖fderiv ℝ G y - fderiv ℝ G 0‖ ≤ (K:ℝ) * ‖z‖ := by
    intro y hy
    rw [← dist_eq_norm]
    exact (hk.dist_le_mul y (e (c hy)).1 0 (mem_of_mem_nhds hU)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp hy) K.coe_nonneg)
  have w := (convex_closedBall (0:ℂ) ‖z‖).norm_image_sub_le_of_norm_fderiv_le'
    (fun y hy => (e (c hy)).2) l (mem_closedBall_self (norm_nonneg z))
    (mem_closedBall_zero_iff.mpr le_rfl)
  have j : fderiv ℝ G 0 z = z := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    change z * 1 = z
    exact mul_one z
  rw [b,sub_zero,sub_zero,j,mul_assoc,← sq] at w
  exact w.trans (mul_le_mul_of_nonneg_right (by simp) (sq_nonneg _))

end Welding
end
end ANNS.ChapterIII.Dynamics
