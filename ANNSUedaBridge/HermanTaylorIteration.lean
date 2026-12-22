module

public import ANNSUedaBridge.HermanTaylorTrace

/-! # ANNS III.3.11. Propagation of the corrected orbit estimate. -/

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
theorem TraceEstimate.bound (a : TraceEstimate V F t x K R u i w) (o : FlatOrbit V k t E u)
    (p : TaylorRoom r K E R u d) (l : i ≤ k) (z : ‖w‖ ≤ R-1) :
    ‖trajectory V F t x i w‖ ≤ R := by
  linarith [norm_le_norm_sub_add (trajectory V F t x i w) w,a.near o p l,p.margin]

theorem TraceEstimate.succ (a : TraceEstimate V F t x K R u i w) (o : FlatOrbit V k t E u)
    (p : TaylorRoom r K E R u d) (l : i < k) (z : ‖w‖ ≤ R-1)
    (h : TaylorControl V F r K) : TraceEstimate V F t x K R u (i+1) w := by
  have b := a.bound o p l.le z
  have t₁ := o.positive x i
  have y := o.bound x i l
  have c := (mul_le_mul_of_nonneg_right y p.positive.le).trans_lt p.hol
  have m : ‖trajectory V F t x (i+1) w‖ ≤ R+1 := by
    rw [trajectory,comp_apply]
    apply (norm_le_norm_sub_add _ (trajectory V F t x i w)).trans
    have e := h.step_near ((V:CircleDeg1Lift)^[i] x) t₁ (y.trans p.step) c b
    linarith [p.safety,mul_le_mul_of_nonneg_right y (localCost_pos p.cost p.positive).le]
  refine ⟨?_,m,?_⟩
  · rw [trajectory]
    exact (h.step_hol _ t₁ ((mul_le_mul_of_nonneg_left b t₁.le).trans_lt c)).comp a.hol
  apply (norm_sub_le_norm_sub_add_norm_sub _
    (corrected (halfBend V t x i) (trajectory V F t x i w)) _).trans
  rw [Finset.sum_range_succ,add_comm (∑ j ∈ Finset.range i, localScale V t x j),mul_add]
  exact add_le_add (h.correct _ p.positive t₁ y p.step c b m
    (halfBend_step h.smooth _ _ _) (o.half _ l)) a.error
end Herman
end
end ANNS.ChapterIII.Dynamics
