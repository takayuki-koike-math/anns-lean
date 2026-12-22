module

public import ANNSUedaBridge.HermanRootSum

/-! # ANNS III.3.11. The Brjuno function along the Gauss orbit under the Diophantine bound. -/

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

theorem term_control (h : Irrational θ) (p : 1 ≤ C) (d : ∀ i, cost θ i ≤ C * size θ i)
    (n k : ℕ) : term (alpha θ n) k ≤
      beta (alpha θ n) k * (C*size θ n) + Real.sqrt (beta (alpha θ n) k) * (2*C) := by
  have hh := irrational h n
  have u := mul_le_mul_of_nonneg_left (d (n+k)) (beta_pos hh k).le
  rw [size_shift h,cost] at u
  rw [term,shift h]
  exact u.trans (by linarith only [mul_le_mul_of_nonneg_left (root_log hh k) (by linarith : 0 ≤ C)])

theorem phi_control (h : Irrational θ) (b : IsBrjuno θ) (p : 1 ≤ C)
    (d : ∀ i, cost θ i ≤ C * size θ i) (n : ℕ) :
    phi (alpha θ n) ≤ 8*C * size θ n := by
  have a := irrational h n
  have v := (beta_summable a).mul_right (C*size θ n)
  have w := (roots a).mul_right (2*C)
  apply ((shifted_sum h b n).tsum_le_tsum (term_control h p d n) (v.add w)).trans
  rw [v.tsum_add w,tsum_mul_right,tsum_mul_right]
  have pc : 0 ≤ C := by linarith
  have l := mul_le_mul_of_nonneg_right (beta_total a) (mul_nonneg pc (size_pos h n).le)
  have g := mul_le_mul_of_nonneg_right (root_sum a) (by linarith : 0 ≤ 2*C)
  linarith only [l,g,mul_le_mul_of_nonneg_left (size_four h n) pc]

end Herman
end
end ANNS.ChapterIII.Dynamics
