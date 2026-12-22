module

public import ANNS.ChapterIII.CircleQuadratic
public import ANNS.ChapterIII.QuadraticEstimate

/-! # ANNS III.2.81. The Laplacian is determined by the second-order asymptotic of the circular mean. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Plane

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

open InnerProductSpace
open scoped Laplacian

variable {U : Set ℂ} {f g : ℂ → ℝ} {x z : ℂ} {r ε : ℝ}

theorem polynomial_cont (f : ℂ → ℝ) (x : ℂ) : Continuous (polynomial f x) :=
  (continuous_const.add (fderiv ℝ f x).continuous).add
    (continuous_const.mul ((B f x).continuous.clm_apply continuous_id))

theorem polynomial_average (f : ℂ → ℝ) (x : ℂ) (r : ℝ) :
    circleAverage (polynomial f x) 0 r = f x + r^2 * Δ f x / 4 := by
  let L := fderiv ℝ f x
  let q := fun z ↦ B f x z z
  have hq : Continuous q := (B f x).continuous.clm_apply continuous_id
  have hi : CircleIntegrable L 0 r := L.continuous.continuousOn.circleIntegrable'
  have hj : CircleIntegrable ((2:ℝ)⁻¹ • q) 0 r :=
    (continuous_const.mul hq).continuousOn.circleIntegrable'
  change circleAverage (((fun _ ↦ f x) + ⇑L) + (2:ℝ)⁻¹ • q) 0 r = _
  rw [circleAverage_add ((circleIntegrable_const _ _ _).add hi) hj,
    circleAverage_add (circleIntegrable_const _ _ _) hi,circleAverage_const,linear_average,
    circleAverage_smul,smul_eq_mul]
  unfold q
  rw [quadratic_average,laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,B]
  ring

theorem approximation (hf : ContDiffAt ℝ 2 f x) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), CircleIntegrable f x r ∧
      |circleAverage f x r - (f x + r^2 * Δ f x / 4)| ≤ ε * r^2 := by
  let W := {y | ContDiffAt ℝ 2 f y ∧ |f y - polynomial f x (y-x)| ≤ ε * ‖y-x‖^2}
  have hw : W ∈ 𝓝 x := (hf.eventually (by simp)).and (quadratic_estimate hf hε)
  filter_upwards [small_discs hw] with r h
  have hk : sphere x r ⊆ W := sphere_subset_closedBall.trans h.2
  have hc : ContinuousOn f (sphere x r) := fun _ hy ↦ (hk hy).1.continuousAt.continuousWithinAt
  have hi := hc.circleIntegrable h.1.le
  let p := fun y ↦ polynomial f x (y-x)
  have hp : Continuous p := (polynomial_cont _ _).comp (continuous_id.sub continuous_const)
  have ha : circleAverage p x r = f x + r^2 * Δ f x / 4 := by
    rw [← circleAverage_map_add_const]
    simpa only [p,add_sub_cancel_right] using polynomial_average f x r
  refine ⟨hi,?_⟩
  rw [← ha,← circleAverage_sub hi hp.continuousOn.circleIntegrable']
  refine abs_circleAverage_le_circleAverage_abs.trans ?_
  have ht : ContinuousOn |f-p| (sphere x r) := (hc.sub hp.continuousOn).abs
  have he := circleAverage_mono (ht.circleIntegrable h.1.le)
    (circleIntegrable_const (ε * r^2) x r) (by
      rw [abs_of_pos h.1]
      intro z hz
      exact (hk hz).2.trans_eq (by rw [mem_sphere_iff_norm.mp hz]))
  rwa [circleAverage_const] at he

end ANNS.ChapterIII.Plurisubharmonic.Plane
