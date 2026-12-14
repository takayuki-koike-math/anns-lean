module

public import ANNS.ChapterI.SubmeanPolar

/-! # Formula (57) for bounded truncations on arbitrary disks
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

theorem area (c : ℂ) (hr : 0 ≤ r) : volume.real (ball c r) = π * r^2 := by
  simp [Measure.real,Complex.volume_ball,ENNReal.toReal_ofReal hr,mul_comm]

theorem clipped_integrable (hv : UpperSemicontinuousOn u (closedBall c R)) (b : ℝ) :
    IntegrableOn (clip b u) (ball c R) := by
  by_cases hR : 0 < R
  · have hk : (closedBall c R).Nonempty := ⟨c,mem_closedBall_self hR.le⟩
    obtain ⟨M,hM⟩ := (upper_clip hv b).bddAbove_of_isCompact (isCompact_closedBall c R)
    have h : ∀ x ∈ closedBall c R,clip b u x ≤ M := fun x hx ↦ hM (mem_image_of_mem _ hx)
    refine IntegrableOn.of_bound measure_ball_lt_top ?_ (|b| + |M|) ?_
    · apply aestronglyMeasurable_of_tendsto_ae atTop (f := majorant (closedBall c R) (clip b u))
        (fun n ↦ (majorant_continuous hk h n).aestronglyMeasurable)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact majorant_limit (upper_clip hv b) h (ball_subset_closedBall hx)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      exact abs_bound (floor_le _ _ _) (h x (ball_subset_closedBall hx))
  · simp [ball_eq_empty.mpr (not_lt.mp hR)]

theorem SubharmonicOn.area_clip (hu : SubharmonicOn u U)
    (hs : closedBall c R ⊆ U) (b : ℝ) :
    volume.real (ball c R) * clip b u c ≤ ∫ z in ball c R,clip b u z := by
  have hm : ∀ t : ℝ,0 < t → t < R →
      0 ≤ circleAverage (fun z ↦ clip b u z - clip b u c) c t := by
    intro t ht ht'
    have he := (closedBall_subset_closedBall ht'.le).trans hs
    rw [circleAverage_fun_sub (clip_integrable hu.upper ht.le
      (sphere_subset_closedBall.trans he) b) (circleIntegrable_const _ _ _),circleAverage_const]
    exact sub_nonneg.mpr (hu.circle ht he b)
  have h := area_nonneg hm
  rw [integral_sub (clipped_integrable (hu.upper.mono hs) b)
    (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,smul_eq_mul] at h
  exact sub_nonneg.mp h

theorem formula_57_clip (hu : SubharmonicOn u U) (hR : 0 < R)
    (hs : closedBall c R ⊆ U) (b : ℝ) :
    u c ≤ (↑((π * R^2)⁻¹ * ∫ z in ball c R,clip b u z) : WithBot ℝ) := by
  refine (le_clip b _ _).trans (WithBot.coe_le_coe.mpr ?_)
  rw [le_inv_mul_iff₀ (by positivity)]
  simpa [area c hR.le] using hu.area_clip hs b

end ANNS.OneVariable
