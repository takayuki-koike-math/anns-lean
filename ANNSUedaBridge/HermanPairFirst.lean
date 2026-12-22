module

public import ANNSUedaBridge.HermanPairIdentity

/-! # ANNS III.3.11. Displacement of the first return on the full complex disk. -/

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
variable {F G J : ℂ → ℂ} {w h ξ ζ : ℂ} {s r R d K C : ℝ}
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
theorem return_error_aux (b : |y-1| ≤ 16*u) (p : 0 < u) (q : u ≤ 1/16)
    (l : ‖w‖ ≤ R) (h : ‖ξ-w‖ ≤ d) (a : ℝ) :
    ‖-(a:ℂ) + y*ξ - (w-a)‖ ≤ 2*d + 16*u*R := by
  rw [show -(a:ℂ) + y*ξ - (w-a) = y*(ξ-w) + (↑(y-1:ℝ):ℂ)*w by push_cast;ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  have j : |y| ≤ 2 := abs_le.mpr (by constructor <;> linarith [abs_le.mp b])
  exact add_le_add (mul_le_mul j h (norm_nonneg _) (by norm_num))
    (mul_le_mul b l (norm_nonneg _) (by positivity))

theorem ReturnRoom.first_disk (a : ReturnRoom V H F θ n x E u r K R d) :
    DiskJet R d (discrepancy (localReturn V θ n x) (complexReturn F θ n x)) := by
  have e (w : ℂ) (z : ‖w‖ ≤ R) := a.approx (delay_mono a.returns.arc.irr n) x z
  have h := a.budget
  have m := errorCost_pos h.cost h.positive
  have o := a.returns.orbit.rate
  have k := h.small
  refine ⟨le_trans (by positivity) h.budget,fun w z => ?_,fun w z => ?_⟩
  · unfold discrepancy
    rw [a.first_exact]
    exact (analyticAt_const.add (e _ z).1).sub (analyticAt_id.add analyticAt_const)
  simp only [discrepancy,a.first_exact,add_comm w,add_sub_add_left_eq_sub]
  exact (e _ z).2
end Herman
end
end ANNS.ChapterIII.Dynamics
