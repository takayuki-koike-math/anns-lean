module

public import ANNS.ChapterIII.DiskLogBound

/-! # ANNS III.2.102. Passing to lines and the sharp coefficient on a disk by a one-sided limit -/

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

theorem disk_bound {f : ℂ → WithBot ℝ} {U : Set ℂ} (hu : IsOpen U)
    (hf : SubharmonicOn f U) (hc : Rate f 0 c) (hr : 1 ≤ R)
    (hs : closedBall 0 R ⊆ U) (hm : ∀ z ∈ sphere (0:ℂ) R, f z ≤ (M : WithBot ℝ)) :
    f 1 ≤ (↑(M - c * Real.log (R ^ 2)) : WithBot ℝ) := by
  cases he : f 1 with
  | bot => exact bot_le
  | coe a =>
    apply WithBot.coe_le_coe.mpr
    have h : Tendsto (fun b : ℝ ↦ b) (𝓝[<] c) (𝓝 c) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto (tendsto_const_nhds.sub (h.mul_const _)) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact WithBot.coe_le_coe.mp (he ▸ strict_disk_bound hu hf hc hb hr hs hm)

variable [NormedSpace ℂ E]

theorem line_distance (x v : E) (z : ℂ) : ‖line x v z - x‖ = ‖z‖ * ‖v‖ := by
  rw [line,add_sub_cancel_left,norm_smul]

theorem line_punctured (x : E) {v : E} (hv : v ≠ 0) :
    Tendsto (line x v) (𝓝[≠] 0) (𝓝[≠] x) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨by simpa only [line_zero] using
    ((line_cont x v).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)),?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  apply norm_sub_pos_iff.mp
  rw [line_distance]
  exact mul_pos (norm_pos_iff.mpr hz) (norm_pos_iff.mpr hv)

theorem Rate.line (h : Rate u x c) {v : E} (hv : v ≠ 0) :
    Rate (u ∘ Plurisubharmonic.line x v) 0 c := by
  obtain ⟨B,hB⟩ := h
  refine ⟨c * Real.log (‖v‖ ^ 2) + B,?_⟩
  filter_upwards [(line_punctured x hv).eventually hB,self_mem_nhdsWithin] with t ht he
  refine ht.trans_eq (congrArg (fun z : ℝ ↦ (z : WithBot ℝ)) ?_)
  rw [logSqDist,line_distance,mul_pow,Real.log_mul
    (pow_ne_zero _ (norm_ne_zero_iff.mpr he)) (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),
    logSqDist,sub_zero,mul_add,add_assoc]

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
