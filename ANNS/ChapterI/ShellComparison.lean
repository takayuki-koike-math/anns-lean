module

public import ANNS.ChapterI.ShellCircle

/-! # Monotone circular means from harmonic comparison on the outer disk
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

open TopologicalSpace
variable {Ω : Opens ℂ}

def Comparison (v : ℂ → ℝ) (R : ℝ) : Prop :=
  ∀ g : ℂ → ℝ,HarmonicOnNhd g (ball 0 R) → UpperSemicontinuousOn (-g) (closedBall 0 R) →
    (∀ z ∈ sphere (0 : ℂ) R,v z ≤ g z) → ∀ z ∈ closedBall (0 : ℂ) R,v z ≤ g z

theorem poisson_zero (v : ℂ → ℝ) (hR : 0 < R) :
    poisson v R 0 = circleAverage v 0 R := by
  rw [poisson,ite_eq_left (mem_ball_self hR)]
  apply circleAverage_congr_sphere
  rw [abs_of_pos hR]
  intro x hx
  change poissonKernel 0 0 x * v x = v x
  simp [poissonKernel_def,mem_sphere_zero_iff_norm.mp hx,hR.ne']

theorem circle_mono_of_compare (hv : UpperSemicontinuousOn v (closedBall (0 : ℂ) R))
    (hb : ∀ x,b ≤ v x) (hc : Comparison v R) (hr : 0 ≤ r) (hl : r < R) :
    circleAverage v 0 r ≤ circleAverage v 0 R := by
  have hR := hr.trans_lt hl
  let K := sphere (0 : ℂ) R
  have hK : K.Nonempty := ⟨_,circleMap_mem_sphere _ hR.le 0⟩
  have hv' : UpperSemicontinuousOn v K := hv.mono sphere_subset_closedBall
  obtain ⟨M,hM⟩ := hv'.bddAbove_of_isCompact (isCompact_sphere _ _)
  have h : ∀ x ∈ K,v x ≤ M := fun x hx ↦ hM (mem_image_of_mem _ hx)
  let f := majorant K v
  have hcont (n : ℕ) : Continuous (f n) := majorant_continuous hK h n
  have hi (n : ℕ) : CircleIntegrable (f n) 0 R := (hcont n).continuousOn.circleIntegrable'
  have hj : CircleIntegrable v 0 r := circle_integrable
    (hv.mono (by rw [abs_of_nonneg hr];exact sphere_subset_closedBall.trans (closedBall_subset_closedBall hl.le))) (fun x _ ↦ hb x)
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (circle_bounded_limit (f := f) hR hi
    (|b|+|M|) (fun n x hx ↦ abs_bound ((hb x).trans (majorant_point h n hx))
      (majorant_upper hK h n x)) (fun x hx ↦ majorant_limit hv' h hx))
  apply Eventually.of_forall
  intro n
  have hp := poisson_harmonic (hi n)
  have he := hc _ hp (poisson_lower (hcont n).continuousOn hR)
    (fun y hy ↦ by rw [poisson_sphere _ hy];exact majorant_point h n hy)
  have hs : closedBall (0 : ℂ) |r| ⊆ ball 0 R := by
    rw [abs_of_nonneg hr];exact closedBall_subset_ball hl
  have hh := hp.mono hs
  exact (circleAverage_mono hj (hh.continuousOn.mono sphere_subset_closedBall).circleIntegrable'
    (fun y hy ↦ he _ (ball_subset_closedBall (hs (sphere_subset_closedBall hy))))).trans_eq
      (hh.circleAverage_eq.trans (poisson_zero _ hR))

theorem circle_mono (hu : SubharmonicOn u U) (hs : closedBall c R ⊆ U)
    (b : ℝ) (hr : 0 ≤ r) (hle : r ≤ R) :
    circleAverage (clip b u) c r ≤ circleAverage (clip b u) c R := by
  rcases hle.eq_or_lt with rfl|hl
  · exact le_rfl
  have h : closedBall (0 : ℂ) R ⊆ (fun z ↦ z + c) ⁻¹' U := by
    intro z hz
    exact hs (by simpa [mem_closedBall,dist_eq_norm] using hz)
  rw [← circleAverage_map_add_const (R := r),← circleAverage_map_add_const (c := c) (R := R)]
  exact circle_mono_of_compare ((upper_clip (hu.translate c).upper b).mono h)
    (floor_le _ _) (fun _ hg hu' hh _ hz ↦ (hu.translate c).compare h hg hu' hh hz) hr hl

end Radial

end ANNS.OneVariable
