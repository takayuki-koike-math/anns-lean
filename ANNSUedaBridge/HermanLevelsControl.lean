module

public import ANNSUedaBridge.HermanLevelsSquares

/-! # ANNS III.3.11. Simultaneous controls through arbitrarily long returns. -/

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
theorem localScale_step (s : SmoothPair V) (t a : ℝ) (i : ℕ) :
    localScale V t a (i+1) =
      localScale V t a i * deriv (V:CircleDeg1Lift) ((V:CircleDeg1Lift)^[i] a) := by
  rw [localScale,localScale,s.velocity_exp,s.velocity_exp,slopeSum,Finset.sum_range_succ,
    Real.exp_add,logSlope,Real.exp_log (s.pos _)]
  exact (mul_assoc _ _ _).symm

/-- The cost E is fixed once for the given lift. M can be made as
small as desired while the length of the orbit tends to infinity. -/
theorem Circuit.controls (c : Circuit V H θ) : ∃ E, 0 < E ∧ ∀ M, 0 < M →
    ∀ᶠ k in atTop, ∃ x, Shortest V H θ (2*k) x M ∧
      ScaleControl V (delay θ (2*k+1)) (minLength V θ (2*k) x) E M := by
  obtain ⟨L,u⟩ := c.smooth.slope_bound
  refine ⟨stretchCost L,stretch_pos _,fun _ h => ?_⟩
  filter_upwards [c.shortest h] with k j
  obtain ⟨x,d⟩ := j
  exact ⟨x,d,d.control u⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
