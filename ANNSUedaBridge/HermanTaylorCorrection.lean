module

public import ANNSUedaBridge.HermanTaylorStep

/-! # ANNS III.3.11. Cancellation of the changing quadratic jet. -/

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
def corrected (a : ℝ) (w : ℂ) := w - a*w^2

theorem corrected_sub (a : ℝ) (w : ℂ) : ‖corrected a w - w‖ = |a| * ‖w‖^2 := by
  rw [corrected,sub_right_comm,sub_self,zero_sub,norm_neg,norm_mul,norm_pow,
    norm_real,Real.norm_eq_abs]

theorem corrected_error {a b c : ℝ} (h : b = a+c) (w ξ : ℂ) :
    ‖corrected b ξ - corrected a w‖ ≤
      ‖ξ-w-c*w^2‖ + |b| * ‖ξ-w‖*(‖ξ‖+‖w‖) := by
  rw [corrected,corrected,show ξ-b*ξ^2 - (w-a*w^2) = ξ-w-c*w^2-b*(ξ-w)*(ξ+w) by
    rw [h,ofReal_add]; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,norm_real,Real.norm_eq_abs]
  gcongr
  exact norm_add_le _ _

def errorCost (K R : ℝ) := K*R^3 + localCost K R*(2*R+1)

theorem errorCost_pos (o : 0 < K) (p : 0 < R) : 0 < errorCost K R := by
  have := localCost_pos o p
  unfold errorCost
  positivity
end Herman
end
end ANNS.ChapterIII.Dynamics
