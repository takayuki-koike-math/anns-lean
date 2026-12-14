module

public import ANNS.ChapterI.TorusDescendingMotion

/-! # I.8.11. The height drops strictly outside the four critical points -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace

namespace ANNS.TorusHeight

open Real CircleHeight
open scoped unitInterval ContDiff

def regularHeight (c : ℝ) : Prop := c ≠ -3 ∧ c ≠ -1 ∧ c ≠ 1 ∧ c ≠ 3

theorem slide_drop (t : I) (p : circle × circle) :
    (chartProduct p).val.1 - (chartProduct (slidePair (t,p))).val.1 =
      t.val / 4 * ((2 + (slidePair (t,p)).2.val.2) * p.1.val.1^2 +
        p.1.val.2^2 * p.2.val.1^2) := by
  simp only [chart_height,slidePair,slide]
  ring

theorem both_poles {x : circle} (h : x.val.1 = 0) :
    x.val.2 = -1 ∨ x.val.2 = 1 := by
  have he : x.val.1^2 + x.val.2^2 = 1 := x.property
  exact (mul_eq_zero.mp (show (x.val.2+1)*(x.val.2-1)=0 by nlinarith)).imp
    (fun h ↦ by linarith) (fun h ↦ by linarith)

theorem drop_nonneg (t : I) (p : circle × circle) :
    (chartProduct (slidePair (t,p))).val.1 ≤ (chartProduct p).val.1 := by
  apply sub_nonneg.mp
  rw [slide_drop]
  have hb : 0 < 2 + (slidePair (t,p)).2.val.2 := by
    linarith [(bounds (slidePair (t,p)).2.property).1]
  have := t.property.1
  change 0 ≤ t.val at this
  positivity

theorem drop_strict (t : I) (ht : 0 < t.val) (p : circle × circle)
    (hp : regularHeight (chartProduct p).val.1) :
    (chartProduct (slidePair (t,p))).val.1 < (chartProduct p).val.1 := by
  apply sub_pos.mp
  rw [slide_drop]
  apply mul_pos (by positivity)
  have hb : 0 < 2 + (slidePair (t,p)).2.val.2 := by
    linarith [(bounds (slidePair (t,p)).2.property).1]
  by_cases h : p.1.val.1 = 0
  · rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_add]
    have hg : p.1.val.2 ≠ 0 := by rcases both_poles h with he|he <;> rw [he] <;> norm_num
    have hn : p.2.val.1 ≠ 0 := by
      intro he
      rcases both_poles h with h1|h1 <;> rcases both_poles he with h2|h2 <;>
        norm_num [regularHeight,chart_height,h1,h2] at hp
    positivity
  · positivity

def push (p : I × torus) : torus := chartProduct (slidePair (p.1,chartProduct.symm p.2))

theorem continuous_push : Continuous push :=
  chartProduct.continuous.comp (continuous_slidePair.comp
    (continuous_fst.prodMk (chartProduct.symm.continuous.comp continuous_snd)))

theorem push_zero (x : torus) : push (0,x) = x := by
  simp [push,slidePair_zero]

theorem push_mono (t : I) (x : torus) : (push (t,x)).val.1 ≤ x.val.1 := by
  simpa only [push,Homeomorph.apply_symm_apply] using drop_nonneg t (chartProduct.symm x)

theorem push_into {c : ℝ} (hc : regularHeight c) (x : torus) (hx : x.val.1 ≤ c) :
    (push (1,x)).val.1 < c := by
  rcases hx.eq_or_lt with rfl|h
  · simpa only [push,Homeomorph.apply_symm_apply] using
      drop_strict 1 (by norm_num) (chartProduct.symm x) (by simpa using hc)
  · exact (push_mono 1 x).trans_lt h

end ANNS.TorusHeight
