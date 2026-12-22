module

public import ANNSUedaBridge.HermanTaylorReturns

/-! # ANNS III.3.11. Holomorphic long-return estimates at all base points. -/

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
theorem ReturnRoom.approx (a : ReturnRoom V H F θ n x E u r K R d)
    (l : j ≤ delay θ (n+1)) (y : ℝ) (z : ‖w‖ ≤ R) :
    AnalyticAt ℂ (trajectory V F (minLength V θ n x) y j) w ∧
      ‖trajectory V F (minLength V θ n x) y j w - w‖ ≤ d :=
  a.taylor.propagate a.returns.orbit a.budget y l (by linarith)

theorem Circuit.complex_returns (c : Circuit V H θ) :
    ∃ F : ℂ → ℂ, (∀ y : ℝ, F y = ((V:CircleDeg1Lift) y : ℂ)) ∧
      ∀ R : ℝ, 0 < R → ∀ d : ℝ, 0 < d → d ≤ 1 →
      ∀ᶠ k in atTop, ∃ x : ℝ,
        let t := minLength V θ (2*k) x
        0 < t ∧ ∀ j ≤ delay θ (2*k+1), ∀ y : ℝ, ∃ G : ℂ → ℂ,
          AnalyticOnNhd ℂ G (closedBall 0 R) ∧ (∀ w ∈ closedBall 0 R, ‖G w - w‖ ≤ d) ∧
          ∀ w : ℂ, F^[j] (y+t*w) = (((V:CircleDeg1Lift)^[j] y:ℝ):ℂ) +
            (localScale V t y j:ℂ)*G w := by
  obtain ⟨F,r,K,a⟩ := c.smooth.taylor
  refine ⟨F,a.lift.axis,fun R p d t l => ?_⟩
  obtain ⟨_,_,_,e⟩ := a.rooms c p t l t
  filter_upwards [e] with k h
  obtain ⟨x,b⟩ := h
  refine ⟨x,b.returns.orbit.pos,fun j s y => ⟨_,?_,?_,
    a.trajectory_eq b.returns.orbit.pos y j⟩⟩
  · exact fun _ hz => (b.approx s y (mem_closedBall_zero_iff.mp hz)).1
  exact fun _ hz => (b.approx s y (mem_closedBall_zero_iff.mp hz)).2
end Herman
end
end ANNS.ChapterIII.Dynamics
