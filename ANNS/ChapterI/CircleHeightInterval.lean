module

public import ANNS.ChapterI.CircleHeightArc
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # I.8.9. Sublevel diffeomorphism and both graph coordinates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function TopologicalSpace Filter Topology
open scoped ContDiff

namespace ANNS.CircleHeight

open Real

def width (c : ℝ) := √((c+1)/2)

theorem width_pos {c : ℝ} (hc : -1 < c) : 0 < width c :=
  sqrt_pos_of_pos (by linarith)

theorem inside {c t : ℝ} (ht : t ∈ Ioo (-width c) (width c)) :
    t^2 < (c+1)/2 := Real.sq_lt.mpr ht

theorem small {c t : ℝ} (hc : c ≤ 1) (ht : t ∈ Ioo (-width c) (width c)) : t^2 < 1 :=
  (inside ht).trans_le (by linarith)

def interval (c : ℝ) (hc : c ≤ 1) : sublevel c ≃ₜ Ioo (-width c) (width c) where
  toFun x := ⟨coord x.val,by
    apply Real.sq_lt.mp
    rw [coord_sq x.property.1 (x.property.2.trans_le hc)]
    linarith [x.property.2]⟩
  invFun t := ⟨arc t.val,arc_mem (small hc t.property).le,by
    change 2*t.val^2-1 < c
    linarith [inside t.property]⟩
  left_inv x := Subtype.ext (arc_coord x.property.1 (x.property.2.trans_le hc))
  right_inv t := Subtype.ext (coord_arc (small hc t.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    exact (smooth_coord (x.property.2.trans_le hc)).continuousAt.comp
      continuous_subtypeVal.continuousAt
  continuous_invFun := (continuous_arc.comp continuous_subtypeVal).subtype_mk _

theorem upper_chart {x : ℝ × ℝ} (hx : x ∈ circle) (hy : 0 < x.2) :
    x.1 ∈ Ioo (-1:ℝ) 1 ∧ upper x.1 = x.2 := by
  change x.1^2+x.2^2=1 at hx
  have h := Real.sq_lt.mp (by nlinarith : x.1^2 < 1)
  exact ⟨by simpa using h,by rw [upper,show 1-x.1^2=x.2^2 by linarith,sqrt_sq hy.le]⟩

theorem lower_chart {x : ℝ × ℝ} (hx : x ∈ circle) (hy : x.2 < 0) :
    x.1 ∈ Ioo (-1:ℝ) 1 ∧ lower x.1 = x.2 := by
  have h : (x.1,-x.2) ∈ circle := by
    change x.1^2 + (-x.2)^2 = 1
    rw [neg_sq]; exact hx
  have k := upper_chart h (neg_pos.mpr hy)
  exact ⟨k.1,by rw [lower,show upper x.1 = -x.2 from k.2,neg_neg]⟩

theorem smooth_polar {t : ℝ} (h : t ∈ Ioo (-1:ℝ) 1) :
    ContDiffAt ℝ ∞ lower t ∧ ContDiffAt ℝ ∞ upper t := by
  have hd : ContDiffAt ℝ ∞ upper t := by
    exact (show ContDiffAt ℝ ∞ (fun x : ℝ ↦ 1 - x^2) t by fun_prop).sqrt (radicand_pos h).ne'
  exact ⟨hd.neg,hd⟩

end ANNS.CircleHeight
