module

public import ANNS.ChapterIII.DiskDilation

/-! # ANNS III.2.88. Testing on scaled unit disks in affine complex lines already suffices in each coordinate domain. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {U V : Set E} {f g : E → WithBot ℝ} {x a v : E} {z : ℂ} {r : ℝ} {n : ℕ}

theorem psh_of_disk_tests (ho : IsOpen U) (hu : UpperSemicontinuousOn f U)
    (ht : ∀ (F : ℂ → E), AnalyticOnNhd ℂ F (ball 0 1) → MapsTo F (ball 0 1) U →
      ∃ w : ℂ → WithBot ℝ, SubharmonicOn w (ball 0 1) ∧ EqOn w (f ∘ F) (ball 0 1)) :
    Psh U f := by
  refine ⟨hu,fun a v _ ↦ ⟨hu.comp (line_cont _ _).continuousOn (fun _ hy ↦ hy),?_⟩⟩
  intro c hc
  obtain ⟨R,hR,hi⟩ := Metric.mem_nhds_iff.mp ((ho.preimage (line_cont a v)).mem_nhds hc)
  let F (z : ℂ) := line a v (c + (R : ℂ) * z)
  have hf : AnalyticOnNhd ℂ F (ball 0 1) := fun _ _ ↦
    (line_analytic a v _).comp (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hm : MapsTo F (ball 0 1) U := by
    intro z hz
    apply hi
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hR]
    rw [mem_ball,dist_zero_right] at hz
    exact mul_lt_of_lt_one_right hR hz
  obtain ⟨w,hw,he⟩ := ht F hf hm
  exact Slice.small_mean hR hw (fun _ hz ↦ he hz)

end ANNS.ChapterIII.Plurisubharmonic
