module

public import ANNS.ChapterIII.LogCutConvergence

/-! # ANNS III.2.89. Identifying the decreasing Jensen limit with the extended logarithm, also at a common zero. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 210000
namespace ANNS.ChapterIII.Plurisubharmonic.Poles

open ANNS.OneVariable Real Metric MeasureTheory Filter Set
open scoped Topology ContDiff Classical

variable {ι X : Type} [Fintype ι] {v : ι → ℂ} {z : ℂ} {b : ℝ}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E} {x : E} {n : ℕ}

variable [Nonempty ι]

def chi (a : ι → ℝ) := Real.log (∑ i, Real.exp (a i))

theorem chi_mono : Monotone (chi (ι := ι)) := by
  intro a b h
  exact Real.log_le_log (ANNS.LogSumExp.sumExp_pos a)
    (Finset.sum_le_sum fun i _ ↦ Real.exp_le_exp.mpr (h i))

theorem compose_eq (F : ι → X → ℂ) (x : X) :
    Jensen.compose chi (fun i ↦ single ∘ F i) x = potential (fun i ↦ F i x) := by
  have h : ∀ b : ℝ,Jensen.compose chi (fun i ↦ single ∘ F i) x < b ↔
      potential (fun i ↦ F i x) < b := by
    intro b
    rw [potential_lt,Jensen.compose,ciInf_lt_iff (OrderBot.bddBelow _)]
    change (∃ j : ℕ,(Real.log (clippedSum F x j) : WithBot ℝ) < b) ↔ _
    constructor
    · rintro ⟨j,hj⟩
      exact (sum_bound x j).trans_lt
        ((Real.log_lt_iff_lt_exp (sum_positive _ _ j)).mp (WithBot.coe_lt_coe.mp hj))
    intro he
    obtain ⟨j,hj⟩ := ((sum_limit F x).eventually (gt_mem_nhds he)).exists
    exact ⟨j,WithBot.coe_lt_coe.mpr ((Real.log_lt_iff_lt_exp (sum_positive _ _ j)).mpr hj)⟩
  apply le_antisymm
  · by_contra! hx
    obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hx)
    exact (lt_irrefl _) ((h c).mpr (hx.trans_eq hc.symm) |>.trans_eq hc)
  by_contra! hx
  obtain ⟨c,hc⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt hx)
  exact (lt_irrefl _) ((h c).mp (hx.trans_eq hc.symm) |>.trans_eq hc)

theorem log_sum_psh (ho : IsOpen U) (F : ι → E → ℂ)
    (hf : ∀ i, AnalyticOnNhd ℂ (F i) U) :
    Psh U (fun z ↦ potential (fun i ↦ F i z)) :=
  (Jensen.extended ho (fun i ↦ log_psh ho (hf i))
    ANNS.ChapterI.mini_exercise_4_10_i chi_mono).congr ho (fun z _ ↦ compose_eq F z)

end ANNS.ChapterIII.Plurisubharmonic.Poles
