module

public import ANNS.ChapterIII.PshAlgebra

/-! # ANNS III.2.102. The punctured logarithmic comparison and the supremum in (174) -/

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

def logSqDist (x y : E) := Real.log (‖y - x‖ ^ 2)

/-- O(1) in (174) is an upper bound uniform on a punctured neighbourhood. -/
def Rate (u : E → WithBot ℝ) (x : E) (c : ℝ) : Prop :=
  ∃ M : ℝ,∀ᶠ y in 𝓝[≠] x,u y ≤ (↑(c * logSqDist x y + M) : WithBot ℝ)

def rates (u : E → WithBot ℝ) (x : E) := {c : ℝ | 0 ≤ c ∧ Rate u x c}

def number (u : E → WithBot ℝ) (x : E) : ℝ := sSup (rates u x)

theorem formula_174 (u : E → WithBot ℝ) (x : E) :
    number u x = sSup {c : ℝ | 0 ≤ c ∧ ∃ M : ℝ,∀ᶠ y in 𝓝[≠] x,
      u y ≤ (↑(c * Real.log (‖y - x‖ ^ 2) + M) : WithBot ℝ)} := rfl

theorem log_lt (h : y ≠ x) (hr : ‖y - x‖ < r) :
    logSqDist x y < Real.log (r ^ 2) :=
  Real.log_lt_log (pow_pos (norm_sub_pos_iff.mpr h) _) (pow_lt_pow_left₀ hr (norm_nonneg _) (by decide))

theorem eventually_log_lt (x : E) (b : ℝ) : ∀ᶠ y in 𝓝[≠] x, logSqDist x y < b := by
  have h : ContinuousAt (fun y ↦ ‖y-x‖ ^ 2) x := by fun_prop
  have hm := h.eventually (gt_mem_nhds (show ‖x-x‖ ^ 2 < Real.exp b by simp [Real.exp_pos]))
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy he
  exact (Real.log_lt_iff_lt_exp (pow_pos (norm_sub_pos_iff.mpr he) 2)).mpr hy

theorem Rate.mono (h : Rate u x c) (hb : b ≤ c) : Rate u x b := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K,?_⟩
  filter_upwards [hK,eventually_log_lt x 0] with y hy hn
  exact hy.trans (WithBot.coe_le_coe.mpr (add_le_add_left
    (mul_le_mul_of_nonpos_right hb hn.le) _))

theorem Rate.of_le (h : Rate u x c)
    (hle : ∀ᶠ y in 𝓝[≠] x, v y ≤ u y + (M : WithBot ℝ)) : Rate v x c := by
  obtain ⟨b,hb⟩ := h
  refine ⟨b+M,?_⟩
  filter_upwards [hb,hle] with y hy hy'
  refine (hy'.trans (add_le_add_left hy _)).trans_eq ?_
  rw [← WithBot.coe_add,add_assoc]

theorem zero_rate (hu : UpperSemicontinuousOn u D) (hd : D ∈ 𝓝 x) : Rate u x 0 := by
  obtain ⟨b,hb⟩ : ∃ b : ℝ,u x < (b : WithBot ℝ) := by
    cases u x with
    | bot => exact ⟨0,WithBot.bot_lt_coe _⟩
    | coe a => exact ⟨a+1,WithBot.coe_lt_coe.mpr (by linarith)⟩
  have h := hu x (mem_of_mem_nhds hd) _ hb
  rw [nhdsWithin_eq_nhds.mpr hd] at h
  refine ⟨b,?_⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with y hy
  simpa using hy.le

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
