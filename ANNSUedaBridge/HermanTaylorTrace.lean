module

public import ANNSUedaBridge.HermanTaylorRoom

/-! # ANNS III.3.11. Removing the quadratic correction at a controlled cost. -/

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
open CircleKAM Renormalization CircleDeg1Lift Convergents
variable {V H P Q W : CircleDeg1Liftˣ} {θ α E L M x y z u v t a b : ℝ}
  {n k j i m : ℕ} {p : ℤ}
open Complex
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r d K C : ℝ}
variable {R : ℝ}
structure TraceEstimate (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (t x K R u : ℝ) (i : ℕ)
    (w : ℂ) : Prop where
  hol : AnalyticAt ℂ (trajectory V F t x i) w
  coarse : ‖trajectory V F t x i w‖ ≤ R+1
  error : ‖corrected (halfBend V t x i) (trajectory V F t x i w) - w‖ ≤
    u*errorCost K R * ∑ j ∈ Finset.range i, localScale V t x j

theorem TraceEstimate.near (a : TraceEstimate V F t x K R u i w) (o : FlatOrbit V k t E u)
    (p : TaylorRoom r K E R u d) (l : i ≤ k) : ‖trajectory V F t x i w - w‖ ≤ d := by
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (corrected (halfBend V t x i) (trajectory V F t x i w)) _).trans
  rw [norm_sub_rev,corrected_sub]
  apply le_trans _ p.budget
  have z := errorCost_pos p.cost p.positive
  have s := p.small
  refine add_le_add ?_ (a.error.trans (mul_le_mul_of_nonneg_left (o.total _ i l) (by positivity)))
  have c := a.coarse
  have y := o.half x l
  exact mul_le_mul y (pow_le_pow_left₀ (norm_nonneg _) c _) (by positivity) s.le
end Herman
end
end ANNS.ChapterIII.Dynamics
