module

public import ANNS.ChapterI.SubmeanPoisson
public import ANNS.ChapterI.SubmeanEnvelope

/-! # I.9.7(i) · weighted submeans for every finite truncation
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

theorem circle_bounded_limit {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ} (hr : 0 < r)
    (hc : ∀ n,CircleIntegrable (f n) c r) (M : ℝ)
    (hM : ∀ n x,x ∈ sphere c r → ‖f n x‖ ≤ M)
    (hl : ∀ x ∈ sphere c r,Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n ↦ circleAverage (f n) c r) atTop (𝓝 (circleAverage g c r)) := by
  simp only [circleAverage_def]
  apply Tendsto.const_smul
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
  · exact Eventually.of_forall fun n ↦ (intervalIntegrable_iff.mp (hc n)).aestronglyMeasurable
  · exact Eventually.of_forall fun n ↦ Eventually.of_forall fun θ _ ↦
      hM _ _ (circleMap_mem_sphere _ hr.le _)
  · exact intervalIntegrable_const
  · exact Eventually.of_forall fun θ _ ↦ hl _ (circleMap_mem_sphere _ hr.le _)

theorem SubharmonicOn.poisson_clip (hu : SubharmonicOn u U) (hs : closedBall (0 : ℂ) R ⊆ U)
    (hw : w ∈ ball (0 : ℂ) R) (b : ℝ) :
    clip b u w ≤ circleAverage (poissonKernel 0 w • clip b u) 0 R := by
  have hR := pos_of_mem_ball hw
  let K := sphere (0 : ℂ) R
  have hK : K.Nonempty := ⟨_,circleMap_mem_sphere _ hR.le 0⟩
  have hv : UpperSemicontinuousOn (clip b u) K :=
    (upper_clip hu.upper b).mono (sphere_subset_closedBall.trans hs)
  obtain ⟨M,hM⟩ := hv.bddAbove_of_isCompact (isCompact_sphere _ _)
  have h : ∀ x ∈ K,clip b u x ≤ M := fun x hx ↦ hM (mem_image_of_mem _ hx)
  let f := majorant K (clip b u)
  let P := poissonKernel 0 w
  have hc (n : ℕ) : Continuous (f n) := majorant_continuous hK h _
  have hi (n : ℕ) : CircleIntegrable (f n) 0 R := (hc n).continuousOn.circleIntegrable'
  have hP : ContinuousOn P K := by simpa [K,abs_of_pos hR] using kernel_cont hw
  obtain ⟨B,hB⟩ := (isCompact_sphere _ _).exists_bound_of_continuousOn hP
  have hg (n : ℕ) : clip b u w ≤ circleAverage (P • f n) 0 R := by
    have e := hu.compare hs (poisson_harmonic (hi n)) (poisson_lower (hc n).continuousOn hR)
      (b := b) (fun y hy ↦ by rw [poisson_sphere _ hy];exact majorant_point h n hy)
      (ball_subset_closedBall hw)
    rwa [poisson,ite_eq_left hw] at e
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (circle_bounded_limit (f := fun n ↦ P • f n) hR
      (fun n ↦ (hi n).continuousOn_smul (kernel_cont hw)) (B * (|b| + |M|)) ?_ ?_)
    (Eventually.of_forall hg)
  · intro n y hy
    change ‖P y * f n y‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hB _ hy) (abs_bound ((floor_le b u y).trans (majorant_point h n hy))
      (majorant_upper hK h n y)) (norm_nonneg _) ((norm_nonneg _).trans (hB _ hy))
  · intro y hy
    exact (majorant_limit hv h hy).const_smul (P y)

/-- ANNS v1.2, p.203. For extended-valued u the integral inequality uses every
lower cutoff, including when u is identically minus infinity. -/
theorem mini_exercise_9_7_i {ρ : ℝ} (hu : SubharmonicOn u (ball 0 r))
    (hρ : ρ < R) (hr : R < r) (hw : w ∈ ball (0 : ℂ) ρ) (b : ℝ) :
    u w ≤ (↑(circleAverage (fun z : ℂ ↦ (R^2 - ‖w‖^2) / ‖z-w‖^2 * clip b u z) 0 R) :
      WithBot ℝ) := by
  have hw' := ball_subset_ball hρ.le hw
  apply (le_clip b _ _).trans
  apply WithBot.coe_le_coe.mpr
  apply (hu.poisson_clip (closedBall_subset_ball hr) hw' b).trans_eq
  apply circleAverage_congr_sphere
  rw [abs_of_pos (pos_of_mem_ball hw')]
  intro z hz
  simp [poissonKernel_def,mem_sphere_zero_iff_norm.mp hz]

end ANNS.OneVariable
