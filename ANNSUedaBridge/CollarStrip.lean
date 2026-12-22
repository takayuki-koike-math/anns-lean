module

public import ANNSUedaBridge.CollarExponential

/-! # ANNS III.3.12. Representatives for the exponential covering. -/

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


theorem deck_eq (h : 0 < A) : deck A z = deck A w ↔ ∃ m : ℤ, z = w + m*A := by
  have ha := ofReal_ne_zero.mpr h.ne'
  rw [deck,deck,spiral_eq]
  apply exists_congr
  intro m
  rw [div_eq_iff ha,add_mul,div_mul_cancel₀ _ ha,add_comm]

theorem deck_period (h : 0 < A) : Periodic (deck A) (A:ℂ) := by
  intro z
  exact (deck_eq h).mpr ⟨1,by simp⟩

theorem deck_lift (hA : 0 < A) (hw : w ≠ 0) :
    ∃ z : ℂ, 0 ≤ z.re ∧ z.re < A ∧ deck A z = w := by
  let u := -logarithm w
  let m := ⌊u.re⌋
  refine ⟨(u-m)*A,?_,?_,?_⟩
  · rw [mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero,sub_re,intCast_re]
    exact mul_nonneg (sub_nonneg.mpr (Int.floor_le _)) hA.le
  · rw [mul_re,ofReal_im,ofReal_re,mul_zero,sub_zero,sub_re,intCast_re]
    exact mul_lt_of_lt_one_left hA (by unfold m; linarith [Int.lt_floor_add_one u.re])
  rw [deck,mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hA.ne')]
  have he : spiral (u - (m:ℂ)) = spiral u := spiral_eq.mpr ⟨-m,by push_cast;ring⟩
  rw [he]
  simp [u,spiral,cyl_log hw]

theorem deck_translate (hA : 1 ≤ A) (e : deck A z = deck A w)
    (hl : -1/32 < z.re) (hr : z.re-A < 1/32)
    (hl' : -1/32 < w.re) (hr' : w.re-A < 1/32) :
    z = w ∨ z = w + A ∨ w = z + A := by
  obtain ⟨m,hm⟩ := (deck_eq (zero_lt_one.trans_le hA)).mp e
  have ht : z.re = w.re + m*A := by rw [hm];simp
  have hu : m < 2 := by
    by_contra! h
    have u : (2:ℝ) ≤ m := by exact_mod_cast h
    nlinarith
  have hv : -2 < m := by
    by_contra! h
    have u : (m:ℝ) ≤ -2 := by exact_mod_cast h
    nlinarith
  interval_cases m
  · right;right;rw [hm];push_cast;ring
  · left;simpa using hm
  · right;left;simpa using hm

end Renormalization
end
end ANNS.ChapterIII.Dynamics
