module

public import ANNSUedaBridge.HermanGrowthScale

/-! # ANNS III.3.11. Comparison with Yoccoz's arithmetic action in the two regimes. -/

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

theorem action_le_exp (L x : ℝ) : action L x ≤ Real.exp x := by
  rcases le_total L x with l|l
  · rw [action,ite_eq_left l]
    exact exp_tangent L x
  rw [low l]

/-- When the logarithmic cost can be paid, use the affine estimate. -/
theorem Growth.affine (g : Growth C L r s) (a : Allowance C A D)
    (p : 0 ≤ L) (q : 0 ≤ x)
    (w : A*x+D + Real.exp (-L)*v ≤ r)
    (l : L ≤ A*x/2 + D/2) :
    A * action L x + v ≤ s := by
  have h : Real.exp L * (Real.exp (-L)*v) = v := by
    rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  have e := a.err
  obtain ⟨c,b,d⟩ := a.positive
  apply le_trans _ g.linear
  rcases le_total L x with u|u
  · rw [action,ite_eq_left u,← mul_assoc,mul_comm A (Real.exp L),mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (show
        A * (x-L+1) + Real.exp (-L)*v ≤ r-L-C by
      nlinarith [mul_nonneg (sub_nonneg.mpr b) p]) (Real.exp_pos L).le)
    rw [mul_add (Real.exp L) _ (Real.exp (-L)*v),h]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (show
        A + Real.exp (-L)*v ≤ r-L-C by
        nlinarith [mul_nonneg (show 0 ≤ A by linarith) q]) (Real.exp_pos L).le)
    rw [low u,mul_add,h,mul_comm (Real.exp L) A]
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr u) (by linarith)) le_rfl

theorem Growth.exponential (g : Growth C L r s) (a : Allowance C A D)
    (q : 0 ≤ x) (j : v ≤ 4*D)
    (t : A*x/2 + D/2 ≤ min r L) :
    A * action L x + v ≤ s := by
  obtain ⟨c,b,d⟩ := a.positive
  have m : x + D/(2*C) ≤ min r L / C := by
    have z := mul_le_mul_of_nonneg_right a.stretch q
    rw [le_div_iff₀ c,add_mul,show D/(2*C)*C = D/2 by field_simp]
    linarith
  have l : 1 ≤ Real.exp x := Real.one_le_exp q
  apply le_of_mul_le_mul_left _ c
  calc
    _ ≤ C * ((A+4*D)*Real.exp x) := by
      apply mul_le_mul_of_nonneg_left _ c.le
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (action_le_exp _ _) (by linarith))
        (j.trans (le_mul_of_one_le_right (by positivity) l))
    _ ≤ Real.exp (x+D/(2*C)) := by
      rw [← mul_assoc,Real.exp_add,mul_comm (Real.exp x)]
      exact mul_le_mul_of_nonneg_right a.curve (Real.exp_pos x).le
    _ ≤ _ := (Real.exp_le_exp.mpr m).trans g.curved

end Herman
end
end ANNS.ChapterIII.Dynamics
