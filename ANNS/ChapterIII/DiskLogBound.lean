module

public import ANNS.ChapterIII.LogarithmicBarrier

/-! # ANNS III.2.102. The disk bound for each strict sub-rate is independent of the additive O(1) constant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.LelongNumber

open Set Filter Topology Metric TopologicalSpace MeasureTheory ANNS.OneVariable
open scoped Classical Topology ContDiff
variable {E F : Type} [NormedAddCommGroup E]
    [NormedAddCommGroup F]
    {x y : E} {u v : E → WithBot ℝ} {D : Set E} {c b M R r : ℝ}

open InnerProductSpace
variable {f : ℂ → WithBot ℝ} {U : Set ℂ}

theorem remove_rate (hu : IsOpen U) (hf : SubharmonicOn f U)
    (hc : Rate f 0 c) (hb : b < c) : SubharmonicOn (f + offset b) U := by
  let V := U ∩ {0}ᶜ
  have hv : IsOpen V := hu.inter isClosed_singleton.isOpen_compl
  have hs := Slice.sum hv (hf.mono inter_subset_left)
    ((offset_subharmonic b).mono inter_subset_right)
  constructor
  · intro z hz a ha
    by_cases hn : z = 0
    · subst z
      obtain ⟨d,rfl⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ha)
      have hl := eventually_nhdsWithin_iff.mp (hc.strict hb (d-1))
      filter_upwards [hl.filter_mono nhdsWithin_le_nhds] with t ht
      by_cases ht0 : t = 0
      · rwa [ht0]
      apply lt_of_le_of_lt ((offset_bound ht0).mpr _)
        (WithBot.coe_lt_coe.mpr (show d-1 < d by linarith))
      simpa [logSqDist] using (ht ht0).le
    have hl := hs.upper z ⟨hz,hn⟩ a ha
    rw [nhdsWithin_eq_nhds.mpr (hv.mem_nhds ⟨hz,hn⟩)] at hl
    exact hl.filter_mono nhdsWithin_le_nhds
  intro z hz
  by_cases hn : z = 0
  · subst z
    exact Eventually.of_forall fun _ _ ↦ by simp [offset]
  exact hs.mean z ⟨hz,hn⟩

theorem strict_disk_bound (hu : IsOpen U) (hf : SubharmonicOn f U)
    (hc : Rate f 0 c) (hb : b < c) (hr : 1 ≤ R)
    (hs : closedBall 0 R ⊆ U) (hm : ∀ z ∈ sphere (0:ℂ) R, f z ≤ (M : WithBot ℝ)) :
    f 1 ≤ (↑(M - b * Real.log (R ^ 2)) : WithBot ℝ) := by
  let B := M - b * Real.log (R ^ 2)
  have ht : ∀ z ∈ sphere (0:ℂ) R,clip B (f + offset b) z ≤ B := by
    intro z hz
    have hn : ‖z‖ = R := by simpa using mem_sphere_iff_norm.mp hz
    have he : z ≠ 0 := norm_pos_iff.mp (hn.symm ▸ (show 0 < R by linarith))
    apply clip_le_iff.mpr
    refine ⟨le_rfl,(offset_bound he).mpr ?_⟩
    rw [hn,show b * Real.log (R ^ 2) + B = M by unfold B; ring]
    exact hm z hz
  have hp := (remove_rate hu hf hc hb).compare (v := fun _ ↦ B) hs
    (harmonicOnNhd_const _) continuous_const.continuousOn.upperSemicontinuousOn
    ht (show (1:ℂ) ∈ closedBall 0 R by simpa using hr)
  have h := (offset_bound (f := f) (b := b) one_ne_zero).mp (clip_le_iff.mp hp).2
  simpa only [norm_one,one_pow,Real.log_one,mul_zero,zero_add] using h

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
