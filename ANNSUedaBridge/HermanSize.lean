module

public import ANNSUedaBridge.HermanStrict

/-! # ANNS III.3.11. The logarithm of the complete denominator and the Diophantine bound. -/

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

def size (θ : ℝ) (n : ℕ) := 4 + Real.log (total θ n)

theorem total_one (h : Irrational θ) (n : ℕ) : 1 ≤ total θ n :=
  (den_one θ _).trans (total_bounds h n).1

theorem size_four (h : Irrational θ) (n : ℕ) : 4 ≤ size θ n :=
  le_add_of_nonneg_right (Real.log_nonneg (total_one h n))

theorem size_pos (h : Irrational θ) (n : ℕ) : 0 < size θ n := by linarith [size_four h n]

theorem size_step (h : Irrational θ) (n : ℕ) : size θ (n+1) = size θ n + cost θ n := by
  rw [size,size,total_rec h,Real.log_mul (inv_pos.mpr (alpha_pos h n)).ne' (total_pos h n).ne',
    cost]
  ring

theorem size_shift (h : Irrational θ) (n k : ℕ) :
    size θ (n+k) = size θ n + Real.log (total (alpha θ n) k) := by
  induction k with
  | zero => simp [total_zero]
  | succ k ih =>
    rw [← Nat.add_assoc,size_step h,ih,total_rec (irrational h n),
      Real.log_mul (inv_pos.mpr (alpha_pos (irrational h n) k)).ne'
        (total_pos (irrational h n) k).ne',shift h,cost]
    ring

theorem size_control (d : Diophantine θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i, cost θ i ≤ C * size θ i := by
  have h := d.irrational
  obtain ⟨c,hc,p,hp,b⟩ := d
  refine ⟨p+|Real.log c|+1,by linarith [abs_nonneg (Real.log c)],?_⟩
  intro i
  have t := (cost_upper h i).trans (add_le_add le_rfl (log_step h hc b i))
  have a := mul_le_mul_of_nonneg_left (Real.log_le_log (den_pos θ i) (total_bounds h i).1)
    (by linarith : 0 ≤ p)
  have u : Real.log (total θ i) = size θ i - 4 := by rw [size];ring
  rw [u] at a
  have j := mul_le_mul_of_nonneg_left (size_four h i) (abs_nonneg (Real.log c))
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),size_four h i,
    neg_le_abs (Real.log c),abs_nonneg (Real.log c)]

end Herman
end
end ANNS.ChapterIII.Dynamics
