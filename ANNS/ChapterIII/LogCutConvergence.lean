module

public import ANNS.ChapterIII.LogOfSquares
public import ANNS.ChapterIII.JensenPsh
public import ANNS.ChapterI.LogSumExp

/-! # ANNS III.2.89. Exponentiating the lower cutoffs in the Appendix and taking their finite sum. -/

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

theorem exp_cut (f : X → ℂ) (x : X) (b : ℝ) :
    Real.exp (cut b (single ∘ f) x) = max (Real.exp b) (‖f x‖ ^ 2) := by
  by_cases h : f x = 0
  · simp [cut,single,h,(Real.exp_pos b).le]
  have hn : 0 < ‖f x‖ ^ 2 := pow_pos (norm_pos_iff.mpr h) 2
  rw [cut_coeff (a := Real.log (‖f x‖ ^ 2)) (by simp [single,h]),
    Real.exp_monotone.map_max,Real.exp_log hn]

def clippedSum (F : ι → X → ℂ) (x : X) (n : ℕ) : ℝ :=
  ∑ i, Real.exp (cut (-n) (single ∘ F i) x)

variable {F : ι → X → ℂ}

theorem sum_bound (x : X) (j : ℕ) : sumSq (fun i ↦ F i x) ≤ clippedSum F x j :=
  Finset.sum_le_sum fun i _ ↦ (le_max_right _ _).trans_eq (exp_cut (F i) x (-j)).symm

theorem sum_limit (F : ι → X → ℂ) (x : X) :
    Tendsto (clippedSum F x) atTop (𝓝 (sumSq fun i ↦ F i x)) := by
  unfold clippedSum sumSq
  refine tendsto_finsetSum _ fun i _ ↦ ?_
  simp_rw [exp_cut]
  have ht : Tendsto (fun j : ℕ ↦ Real.exp (-j)) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  convert ht.max (tendsto_const_nhds (x := ‖F i x‖ ^ 2)) using 2
  exact (max_eq_right (sq_nonneg _)).symm

variable [Nonempty ι]

theorem sum_positive (F : ι → X → ℂ) (x : X) (j : ℕ) :
    0 < clippedSum F x j :=
  ANNS.LogSumExp.sumExp_pos _

end ANNS.ChapterIII.Plurisubharmonic.Poles
