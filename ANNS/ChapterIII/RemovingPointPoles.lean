module

public import ANNS.ChapterIII.SubharmonicRemainder

/-! # ANNS III.2.103. Subtract a pole on a plane domain without losing the rates at distinct points -/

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
open scoped Laplacian ENat

variable {f : ℂ → ℂ} {z : ℂ} {w : ℂ → WithBot ℝ} {U : Set ℂ}

variable {p y : ℂ}

def removePoint (b : ℝ) (p : ℂ) (w : ℂ → WithBot ℝ) := w + offset b ∘ (fun t ↦ t-p)

theorem removePoint_value (w : ℂ → WithBot ℝ) (p : ℂ) (b : ℝ) (h : z ≠ p) :
    removePoint b p w z = w z + (↑(-b * logSqDist p z) : WithBot ℝ) := by
  rw [removePoint,Pi.add_apply,Function.comp_apply,offset,ite_eq_right (sub_ne_zero.mpr h)]
  rfl

theorem removePoint_subharmonic (ho : IsOpen U) (hw : SubharmonicOn w U)
    (hb : 0 ≤ b) (hc : b < c) (hr : Rate w p c) :
    SubharmonicOn (removePoint b p w) U := by
  refine remainder_subharmonic ho (fun _ _ ↦ analyticAt_id.sub analyticAt_const) hw hb ?_
  intro t _ ht
  obtain rfl := sub_eq_zero.mp ht
  have he := (analyticAt_id (𝕜 := ℂ) (z := t)).analyticOrderAt_sub_eq_one_of_deriv_ne_zero
    (by simp)
  exact ⟨he,c,hc,hr⟩

theorem removePoint_rate (w : ℂ → WithBot ℝ) (h : z ≠ p) (b : ℝ) (hr : Rate w z c) :
    Rate (removePoint b p w) z c := by
  let F (t : ℂ) := -b * logSqDist p t
  have hd : ContinuousAt F z :=
    continuousAt_const.mul (((continuousAt_id.sub continuousAt_const).norm.pow 2).log
      (pow_ne_zero _ (norm_sub_pos_iff.mpr h).ne'))
  apply hr.of_le (M := F z + 1)
  have he := hd.eventually (gt_mem_nhds (show F z < F z + 1 by linarith))
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (eventually_ne_nhds h).filter_mono nhdsWithin_le_nhds] with t ht hn
  rw [removePoint_value _ _ _ hn]
  exact add_le_add_right (WithBot.coe_le_coe.mpr ht.le) _

end ANNS.ChapterIII.Plurisubharmonic.LelongNumber
