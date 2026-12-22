module

public import ANNSUedaBridge.HermanTaylorIteration

/-! # ANNS III.3.11. Complex distortion control through a whole long return. -/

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
theorem TaylorControl.trace (h : TaylorControl V F r K) (o : FlatOrbit V k t E u)
    (p : TaylorRoom r K E R u d) (x : ℝ) (l : i ≤ k) (z : ‖w‖ ≤ R-1) :
    TraceEstimate V F t x K R u i w := by
  induction i with
  | zero =>
    refine ⟨analyticAt_id,?_,?_⟩
    · simpa only [trajectory,id_eq] using (show ‖w‖ ≤ R+1 by linarith)
    simp [trajectory,corrected,halfBend,bend_zero]
  | succ i ih => exact (ih (Nat.le_of_succ_le l)).succ o p l z h

theorem TaylorControl.propagate (h : TaylorControl V F r K) (o : FlatOrbit V k t E u)
    (p : TaylorRoom r K E R u d) (x : ℝ) (l : i ≤ k) (z : ‖w‖ ≤ R-1) :
    AnalyticAt ℂ (trajectory V F t x i) w ∧ ‖trajectory V F t x i w-w‖ ≤ d := by
  have j := h.trace o p x l z
  exact ⟨j.hol,j.near o p l⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
