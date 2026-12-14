module

public import ANNS.ChapterI.SubmeanL1

/-! # I.9.6 · independent of any regularity of the L¹ representative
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

theorem SubharmonicOn.le_of_ae {g : ℂ → WithBot ℝ}
    (hu : SubharmonicOn u U) (hU : IsOpen U) (hg : UpperSemicontinuousOn g U)
    (hle : u ≤ᵐ[volume.restrict U] g) (hz : z ∈ U) : u z ≤ g z := by
  by_contra! h
  obtain ⟨x,hx,hx'⟩ := exists_between h
  obtain ⟨b,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hx)
  have he : ∀ᶠ y in 𝓝 z,g y < (b : WithBot ℝ) := by
    rw [← hU.nhdsWithin_eq hz]
    exact hg z hz _ hx
  obtain ⟨r,hr,hs⟩ := (small_discs (inter_mem (hU.mem_nhds hz) (show {y | g y < (b : WithBot ℝ)} ∈ 𝓝 z from he))).exists
  have hs' : closedBall z r ⊆ U := hs.trans inter_subset_left
  have hf : clip b u =ᵐ[volume.restrict (ball z r)] fun _ ↦ b := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae_restrict_of_subset
      (ball_subset_closedBall.trans hs') hle] with y hy h'
    exact le_antisymm (clip_le_iff.mpr
      ⟨le_rfl,h'.trans (le_of_lt (hs (ball_subset_closedBall hy)).2)⟩) (floor_le _ _ _)
  have H := hu.area_clip hs' b
  rw [integral_congr_ae hf,setIntegral_const,smul_eq_mul,area z hr.le] at H
  exact hx'.not_ge ((le_clip b u z).trans
    (WithBot.coe_le_coe.mpr (le_of_mul_le_mul_left H (by positivity))))

theorem mini_exercise_9_6_unique {g : ℂ → WithBot ℝ} (hU : IsOpen U)
    (hu : SubharmonicOn u U) (hg : SubharmonicOn g U)
    (he : u =ᵐ[volume.restrict U] g) : EqOn u g U :=
  fun _ hx ↦ le_antisymm (hu.le_of_ae hU hg.upper he.le hx) (hg.le_of_ae hU hu.upper he.symm.le hx)

end ANNS.OneVariable
