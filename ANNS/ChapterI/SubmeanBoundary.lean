module

public import ANNS.ChapterI.SubmeanUniform

/-! # I.9.7(i) · the untruncated Poisson inequality at every interior point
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

/-- Finiteness at just one point in the domain suffices for integrability
on every boundary circle contained with its disk in the domain. -/
theorem SubharmonicOn.boundary_L1 (hu : SubharmonicOn u U)
    (hU : IsOpen U) (hc : IsPreconnected U) (hne : ∃ x ∈ U,u x ≠ ⊥)
    (hs : closedBall (0 : ℂ) R ⊆ U) (hR : 0 < R) :
    (∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)),u (circleMap 0 R θ) ≠ ⊥) ∧
      CircleIntegrable (realPart u) 0 R := by
  have hd := hu.dense hU hc hne (hs (mem_closedBall_self hR.le))
  obtain ⟨x,hx,he⟩ := Metric.mem_closure_iff.mp hd R hR
  have hw : x ∈ ball (0 : ℂ) R := by rwa [mem_ball,dist_comm]
  obtain ⟨ha,hi,_⟩ := poisson_integral hu hs hw hx
  have hn (z : ℂ) (hz : z ∈ sphere (0 : ℂ) |R|) : poissonKernel 0 x z ≠ 0 :=
    (kernel_pos hw (by rwa [abs_of_pos hR] at hz)).ne'
  have h := hi.continuousOn_smul ((kernel_cont hw).inv₀ hn)
  refine ⟨ha,?_⟩
  unfold CircleIntegrable at h ⊢
  have heq : (fun θ ↦ (poissonKernel 0 x)⁻¹ (circleMap 0 R θ) *
      (poissonKernel 0 x (circleMap 0 R θ) * realPart u (circleMap 0 R θ))) =
      (fun θ ↦ realPart u (circleMap 0 R θ)) := by
    funext θ
    exact inv_mul_cancel_left₀ (kernel_pos hw (circleMap_mem_sphere _ hR.le θ)).ne' _
  rwa [← heq]

/-- The displayed kernel of I.9.7(i), with the actual boundary values.
This also applies at a pole. The first conjunct justifies ignoring the
values of the real function on the exceptional set of angles. -/
theorem mini_exercise_9_7_integral {ρ : ℝ} (hu : SubharmonicOn u (ball 0 r))
    (hne : ∃ x ∈ ball (0 : ℂ) r,u x ≠ ⊥)
    (hρ : ρ < R) (hr : R < r) (hw : w ∈ ball (0 : ℂ) ρ) :
    (∀ᵐ θ ∂volume.restrict (Ioc 0 (2*π)),u (circleMap 0 R θ) ≠ ⊥) ∧
    CircleIntegrable (poissonKernel 0 w • realPart u) 0 R ∧
    u w ≤ (↑(circleAverage (fun z : ℂ ↦ (R^2 - ‖w‖^2) / ‖z-w‖^2 * realPart u z) 0 R) :
      WithBot ℝ) := by
  have hw' := ball_subset_ball hρ.le hw
  have hR := pos_of_mem_ball hw'
  obtain ⟨ha,hi⟩ := hu.boundary_L1 isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
    hne (closedBall_subset_ball hr) hR
  refine ⟨ha,hi.continuousOn_smul (kernel_cont hw'),?_⟩
  by_cases hf : u w = ⊥
  · rw [hf]; exact bot_le
  have h := (poisson_integral hu (closedBall_subset_ball hr) hw' hf).2.2
  have e : u w = (realPart u w : WithBot ℝ) := by
    obtain ⟨x,hx⟩ := WithBot.ne_bot_iff_exists.mp hf
    simp [realPart,← hx]
  rw [e]
  apply WithBot.coe_le_coe.mpr
  apply h.trans_eq
  apply circleAverage_congr_sphere
  rw [abs_of_pos hR]
  intro z hz
  simp [poissonKernel_def,mem_sphere_zero_iff_norm.mp hz]

end ANNS.OneVariable
