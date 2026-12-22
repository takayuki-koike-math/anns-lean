module

public import ANNSUedaBridge.HermanPairFirst

/-! # ANNS III.3.11. The second return and the signed period of a translated lift. -/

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
theorem ReturnRoom.second_disk (a : ReturnRoom V H F θ n x E u r K R d) :
    let f := scaled (localReturn V θ n x) (complexReturn F θ (n+1) x)
    AnalyticOnNhd ℂ f (closedBall 0 R) ∧ ∀ w ∈ closedBall 0 R,
      ‖f w - (w - backwardLength V θ n x)‖ ≤ 2*d+16*u*R := by
  dsimp only
  rw [a.second_exact]
  constructor
  · intro w z
    exact analyticAt_const.add (analyticAt_const.mul
      (a.approx le_rfl x (mem_closedBall_zero_iff.mp z)).1)
  intro w z
  have j := mem_closedBall_zero_iff.mp z
  exact return_error_aux (a.returns.next_velocity a.size) a.budget.small a.size j
    (a.approx le_rfl x j).2 _

theorem Circuit.period_length (c : Circuit V H θ) (n : ℕ) (x : ℝ) :
    (localReturn V θ n x:CircleDeg1Lift).translationNumber = signedError θ n := by
  let J := (H * rigid x:CircleDeg1Liftˣ)
  have h : Semiconj (J:CircleDeg1Lift) (localReturn V θ n x:CircleDeg1Lift)
      (rigid (signedError θ n):CircleDeg1Lift) := by
    intro y
    rw [show J = H*rigid x from rfl,Units.val_mul,mul_apply,mul_apply,rigid_apply,
      rigid_apply,rigid_apply,localReturn,rebase_apply,show x+((lap V θ n:CircleDeg1Lift) (x+y) - x) = (lap V θ n:CircleDeg1Lift) (x+y) by ring,
      c.lap_formula,add_comm]
  exact (translationNumber_eq_of_semiconj h).trans (translationNumber_translate _)
end Herman
end
end ANNS.ChapterIII.Dynamics
