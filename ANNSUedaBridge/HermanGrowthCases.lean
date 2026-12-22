module

public import ANNSUedaBridge.HermanGrowthThreshold

/-! # ANNS III.3.11. Sufficient estimates in the two regimes and on the exact height sequence. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Herman
open Brjuno Renormalization CircleKAM
variable {θ C L x y r s t u v A B D : ℝ} {n m i j k : ℕ} {w : ℕ → ℝ}

theorem Growth.of_low (p : 1 ≤ C) (l : r ≤ L+C)
    (b : Real.exp (r/C) ≤ C*s) :
    Growth C L r s := by
  have e : 0 < C := by linarith
  have j : 0 < s := pos_of_mul_pos_right ((Real.exp_pos _).trans_le b) e.le
  refine ⟨(mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos L).le
    (by linarith : r-L-C ≤ 0)).trans j.le,?_⟩
  exact (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_left _ _) e.le)).trans b

theorem Growth.of_high (p : 1 ≤ C) (z : 0 ≤ L) (l : L+C ≤ r)
    (b : Real.exp L * (r-L-C+1) ≤ s) :
    Growth C L r s := by
  have e : 0 < C := by linarith
  have t : Real.exp L ≤ s :=
    (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith : 1 ≤ r-L-C+1)).trans b
  refine ⟨(mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le).trans b,?_⟩
  apply le_trans _ (le_mul_of_one_le_left ((Real.exp_pos L).le.trans t) p)
  exact (Real.exp_le_exp.mpr ((div_le_iff₀ e).mpr
    ((min_le_right _ L).trans (le_mul_of_one_le_right z p)))).trans t

theorem height_growth (θ : ℝ) (n : ℕ) :
    Growth 1 (cost θ n) (height θ n) (height θ (n+1)) := by
  rw [height]
  constructor
  · apply le_trans _ (tangent_bound (le_refl (cost θ n)) (height θ n))
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  · rw [div_one,one_mul]
    rcases le_total (height θ n) (cost θ n) with p|p
    · rw [min_eq_left p,low p]
    · rw [min_eq_right p,action,ite_eq_left p]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (by linarith)

end Herman
end
end ANNS.ChapterIII.Dynamics
