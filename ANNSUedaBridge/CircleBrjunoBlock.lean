module

public import ANNSUedaBridge.CircleBrjunoFourier

/-! # ANNS III.3.11. The finite block to invert and the size of the omitted Fourier tail. -/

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
namespace CircleKAM
open Brjuno
variable {θ A B C M R r s d q k x y : ℝ} {n j i m : ℕ}
open Complex Renormalization MeasureTheory
open scoped ComplexConjugate
variable {z w : ℂ} {F G H U : ℂ → ℂ} {l p : ℤ}


def block (q : ℝ) := Finset.Icc (-⌊q/2⌋) ⌊q/2⌋

theorem mem_block : l ∈ block q ↔ 2*|(l:ℝ)| ≤ q := by
  rw [block,Finset.mem_Icc,← abs_le,Int.le_floor,Int.cast_abs,le_div_iff₀' (by norm_num)]

theorem block_neg (h : l ∈ block q) : -l ∈ block q := by
  simpa only [mem_block,Int.cast_neg,abs_neg] using h

theorem Stage.block_zero (s : Stage θ k q d) : 0 ∈ block q := by
  rw [mem_block,Int.cast_zero,abs_zero,mul_zero]
  exact zero_le_one.trans s.one

theorem Stage.gap_lower (s : Stage θ k q d) (hl : l ∈ block q) (hn : l ≠ 0) :
    2/q ≤ ‖wv l θ-1‖ := by
  rw [gap_wv]
  apply s.small _ (Int.natAbs_pos.mpr hn)
  rw [mem_block] at hl
  rw [← Int.cast_natCast (R := ℝ) l.natAbs,Int.natCast_natAbs,Int.cast_abs]
  exact hl

def truncate (F : ℂ → ℂ) (q : ℝ) (z : ℂ) := ∑ l ∈ block q, modeAt F l z

theorem Stage.tail (s : Stage θ k q d) (h : Signal F r M) (hz : z ∈ band (r-d)) :
    ‖F z - truncate F q z‖ ≤ M * Real.exp (-61*k) := by
  have e := h.reconstruct s.pos hz
  have t := e.summable.sum_add_tsum_compl (s := block q)
  rw [e.tsum_eq] at t
  let a := M * Real.exp (-(d*q))
  have pa : 0 ≤ a := mul_nonneg h.nonneg (Real.exp_pos _).le
  have u := (decay_summable s.pos).mul_left a
  have v := u.subtype (fun i => i ∉ block q)
  have w := e.summable.subtype (fun i => i ∉ block q)
  rw [← t,truncate,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm w.norm).trans ((w.norm.tsum_le_tsum ?_ v).trans ?_)
  · intro n
    exact h.high s.pos hz (le_of_not_ge (fun hw => n.2 (mem_block.mpr hw)))
  · refine (Summable.tsum_subtype_le (fun n => a * decay d n) (↑(block q) : Set ℤ)ᶜ
      (fun n => mul_nonneg pa (decay_pos d n).le) u).trans ?_
    rw [tsum_mul_left]
    apply (mul_le_mul_of_nonneg_left s.decay_bound pa).trans
    unfold a
    rw [mul_assoc,← Real.exp_add,s.prod,show -(64*k)+3*k = -61*k by ring]

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
