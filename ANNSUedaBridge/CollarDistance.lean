module

public import ANNSUedaBridge.CollarProjection

/-! # ANNS III.3.12. The small disk misses the entire nonsmooth box. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
open Complex
variable {J L T : ℂ → ℂ} {v : ℂ}
open ANNS.ChapterIII.SmallCycles
variable {κ ζ μ : ℂ}


theorem far_lift (hA : 1 ≤ A) (hz : z ≠ 0) (hu : z ≠ node A) (hb : ‖z‖ ≤ 2)
    (e : deck A v = ratio A z) : 8 < ‖v‖ := by
  have ha := zero_lt_one.trans_le hA
  by_contra! hn
  have u := deck_difference hA (show ‖-v‖ ≤ 8 by rwa [norm_neg])
  rw [projected_gap hz hu e,norm_div,norm_neg,node_norm ha,
    div_le_iff₀ (norm_pos_iff.mpr hz),div_mul_eq_mul_div,div_le_div_iff_of_pos_right ha,diameter] at u
  nlinarith [factor_pos]

theorem allowed_lift (hA : 1 ≤ A) (hz : z ≠ 0) (hu : z ≠ node A) (hb : ‖z‖ ≤ 2)
    (e : deck A v = ratio A z) (hl : -1/32 < v.re) (hr : v.re-A < 1/32) :
    Allowed A v := by
  refine ⟨hl,hr,?_⟩
  by_cases h : 3 < |v.im|
  · exact .inl h
  have b := (not_lt.mp h)
  right
  have ht : ∀ w : ℂ, deck A w = ratio A z → |w.im| ≤ 3 → 3 < |w.re| := by
    intro w hw h'
    linarith only [far_lift hA hz hu hb hw,norm_le_abs_re_add_abs_im w,h']
  have u := ht _ e b
  have t := ht (v-A) (by rw [(deck_period (zero_lt_one.trans_le hA)).sub_eq,e]) (by simpa)
  simp only [sub_re,ofReal_re] at t
  rw [lt_abs] at u t
  constructor
  · rcases u with u|u <;> linarith
  · rcases t with t|t <;> linarith

end Renormalization
end
end ANNS.ChapterIII.Dynamics
