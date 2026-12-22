module

public import ANNSUedaBridge.HermanWidthBound

/-! # ANNS III.3.11. Constants for the comparison between strip widths and arithmetic heights. -/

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

/-- Two lower estimates for the next strip width, in turns.
Only the weaker exponential bound at min(r,L) is required. -/
structure Growth (C L r s : ℝ) : Prop where
  linear : Real.exp L * (r - L - C) ≤ s
  curved : Real.exp (min r L / C) ≤ C * s

/-- The allowance D absorbs the absolute terms in one renormalization. -/
structure Allowance (C A D : ℝ) : Prop where
  const : 1 ≤ C
  stretch : 2*C ≤ A
  err : 2*(A+C) ≤ D
  curve : C * (A+4*D) ≤ Real.exp (D/(2*C))

theorem allowance (h : 1 ≤ C) (a : 2*C ≤ A) :
    ∃ D, Allowance C A D := by
  let D := max (2*(A+C)) (80*C^3)
  have y : 2*(A+C) ≤ D := le_max_left _ _
  have z : 80*C^3 ≤ D := le_max_right _ _
  have p : 0 < C := by linarith
  have q : 0 < D := by linarith
  refine ⟨D,h,a,y,?_⟩
  calc
    _ ≤ C * (5*D) := mul_le_mul_of_nonneg_left (by linarith) p.le
    _ ≤ (D/(4*C))^2 := by
      rw [div_pow,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right z q.le]
    _ ≤ Real.exp (D/(4*C))^2 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (D/(4*C))]) 2
    _ = _ := by rw [sq,← Real.exp_add]; congr 1; ring

theorem Allowance.positive (a : Allowance C A D) : 0 < C ∧ 1 ≤ A ∧ 0 < D := by
  rcases a with ⟨h,t,b,_⟩
  exact ⟨by linarith,by linarith,by linarith⟩

end Herman
end
end ANNS.ChapterIII.Dynamics
