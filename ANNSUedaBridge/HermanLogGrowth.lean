module

public import ANNSUedaBridge.HermanNonDiophantine

/-! # ANNS III.3.11. Comparing growth of the arithmetic heights with the repeated squares. -/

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
namespace Herman
open Brjuno Renormalization
variable {θ x y z r t A B C L : ℝ} {m n i j k : ℕ}
variable {a : ℕ → ℕ} {u : ℕ → ℝ}
open ANNS.ChapterI
variable {v : ℕ → ℝ}

theorem growth_of_below (p : 100 ≤ r) (b : r ≤ L+24) :
    3*Real.log r ≤ Real.log (action L r) := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < r/10)
  rw [Real.log_div (by linarith : r ≠ 0) (by norm_num)] at h
  have q : 3*Real.log r ≤ r-24 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have u := tangent_bound (by linarith : r-24 ≤ L) r
  have v : Real.exp (r-24) ≤ action L r :=
    (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith : 1 ≤ r-(r-24)+1)).trans u
  have t := Real.log_le_log (Real.exp_pos _) v
  rw [Real.log_exp] at t
  exact q.trans t

theorem power_log (n : ℕ) :
    Real.log (2*power (n+1)) ≤ 2 * Real.log (2*power n) := by
  have t := power_pos n
  rw [power,Real.log_mul two_ne_zero (by positivity),Real.log_pow,Real.log_mul two_ne_zero t.ne']
  push_cast
  linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]

theorem growth_compare (l : 0 < u 0) (p : ∀ i, 3*u i ≤ u (i+1))
    (b : ∀ i, v (i+1) ≤ 2*v i) : ∃ n, v n < u n := by
  obtain ⟨n,k⟩ := pow_unbounded_of_one_lt (v 0/u 0) (by norm_num : (1:ℝ)<3/2)
  rw [div_pow,div_lt_div_iff₀ l (by positivity)] at k
  have c (j : ℕ) : 3^j * u 0 ≤ u j ∧ v j ≤ 2^j * v 0 := by
    induction j with
    | zero => simp
    | succ i ih =>
      simp only [pow_succ',mul_assoc]
      constructor <;> linarith [ih.1,ih.2,p i,b i]
  exact ⟨n,by linarith [(c n).1,(c n).2]⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
