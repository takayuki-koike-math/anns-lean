module

public import ANNSUedaBridge.CircleBrjunoTaylor

/-! # ANNS III.3.11. Exponential tolerances, products and losses. -/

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
variable {f H₀ X : CircleDeg1Lift}
variable {V : CircleDeg1Liftˣ} {W : ℝ}


def wt (k a : ℝ) := Real.exp (-a*k)
theorem wt_pos (k a : ℝ) : 0 < wt k a := Real.exp_pos _
theorem wt_mul (k a b : ℝ) : wt k a * wt k b = wt k (a+b) := by
  unfold wt
  rw [← Real.exp_add]
  congr 1
  ring

theorem wt_le (hk : 1 ≤ k) (h : x ≤ y) : wt k y ≤ wt k x := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h) (by linarith))

theorem wt_double (hk : 1 ≤ k) (h : x + 1 ≤ y) : 2 * wt k y ≤ wt k x := by
  have t : 2 ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
  have u : Real.exp k = wt k (-1) := by simp [wt]
  rw [u] at t
  apply (mul_le_mul_of_nonneg_right t (wt_pos k y).le).trans
  rw [wt_mul]
  exact wt_le hk (by linarith)

theorem wt_add (hk : 1 ≤ k) (a : x+1 ≤ y) (b : x+1 ≤ A) :
    wt k y + wt k A ≤ wt k x :=
  (add_le_add (wt_le hk a) (wt_le hk b)).trans (by rw [← two_mul]; exact wt_double hk le_rfl)

theorem Stage.wt_le (s : Stage θ k q d) (h : 1 ≤ x) : wt k x ≤ d :=
  (CircleKAM.wt_le s.large h).trans (by simpa [wt] using s.min_debit)

theorem Stage.loss (s : Stage θ k q d) (h : x+1 ≤ y) : wt k y / d ≤ wt k x := by
  rw [show wt k y / d = wt k y * (1/d) by ring]
  apply (mul_le_mul_of_nonneg_left s.max_price (wt_pos k y).le).trans
  rw [show Real.exp k = wt k (-1) by simp [wt],wt_mul]
  exact CircleKAM.wt_le s.large (by linarith)

theorem tolerance_step (k : ℝ) : wt (k * (3/2)) 64 = wt k 96 := by
  unfold wt
  congr 1
  ring

end CircleKAM
end
end ANNS.ChapterIII.Dynamics
