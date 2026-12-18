module

public import ANNS.ChapterIII.PshAlgebra
public import ANNS.ChapterI.SubharmonicLog

/-! # ANNS III.2.89. Logarithms of squared norms with prescribed poles. The one-component function is the one in I.9.5. -/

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

def single (z : ℂ) : WithBot ℝ := if z = 0 then ⊥ else ↑(Real.log (‖z‖ ^ 2))

def sumSq (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖ ^ 2

def potential (v : ι → ℂ) : WithBot ℝ :=
  if sumSq v = 0 then ⊥ else ↑(Real.log (sumSq v))

theorem single_logSq (f : ℂ → ℂ) : single ∘ f = logSq f := rfl

theorem single_lt : single z < b ↔ ‖z‖ ^ 2 < Real.exp b :=
  logSq_lt (f := id) (z := z) b

theorem sumSq_nonneg (v : ι → ℂ) : 0 ≤ sumSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem sumSq_zero : sumSq v = 0 ↔ ∀ i,v i = 0 := by
  simp [sumSq,Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖v i‖)]

theorem pole : potential v = ⊥ ↔ ∀ i,v i = 0 := by
  by_cases h : sumSq v = 0
  · exact iff_of_true (by simp [potential,h]) (sumSq_zero.mp h)
  simp [potential,h,← sumSq_zero]

theorem potential_lt : potential v < b ↔ sumSq v < Real.exp b := by
  by_cases h : sumSq v = 0
  · simp [potential,h,Real.exp_pos]
  rw [potential,ite_eq_right h,WithBot.coe_lt_coe]
  exact Real.log_lt_iff_lt_exp (lt_of_le_of_ne (sumSq_nonneg v) (Ne.symm h))

theorem log_psh {f : E → ℂ} (ho : IsOpen U) (hf : AnalyticOnNhd ℂ f U) :
    Psh U (single ∘ f) := by
  refine ⟨?_,fun a v _ ↦ ?_⟩
  · intro x hx t ht
    cases t with
    | bot => exact (not_lt_bot ht).elim
    | coe b =>
      have h := (hf.continuousOn x hx).norm.pow 2
      filter_upwards [h.eventually (gt_mem_nhds (single_lt.mp ht))] with y hy
      exact single_lt.mpr hy
  exact mini_exercise_9_5_subharmonic (f := f ∘ line a v) (ho.preimage (line_cont a v))
    (fun z hz ↦ ((hf _ hz).comp (line_analytic a v z)).differentiableAt.differentiableWithinAt)

end ANNS.ChapterIII.Plurisubharmonic.Poles
