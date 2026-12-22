module

public import ANNSUedaBridge.HermanPairLift

/-! # ANNS III.3.11. Exact formulas in terms of the normalized orbits. -/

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
theorem TaylorControl.return_identity (a : TaylorControl V F r K) (p : 0 < t)
    (θ : ℝ) (n : ℕ) (x : ℝ) (w : ℂ) :
    complexReturn F θ n x (t*w) / (t:ℂ) =
      ((offsetAt (lap V θ n) x / t:ℝ):ℂ) +
        ((velocity V (delay θ n) x:ℝ):ℂ) * trajectory V F t x (delay θ n) w := by
  rw [complexReturn,a.trajectory_eq p,offsetAt,lap,iterateShift_apply,localScale]
  push_cast
  have h := ofReal_ne_zero.mpr p.ne'
  field_simp
  ring

theorem ReturnRoom.first_exact (a : ReturnRoom V H F θ n x E u r K R d) :
    scaled (localReturn V θ n x) (complexReturn F θ n x) =
      fun w => 1 + trajectory V F (minLength V θ n x) x (delay θ n) w := by
  funext w
  rw [scaled,return_length,a.taylor.return_identity a.returns.orbit.pos,a.returns.first_velocity,
    ofReal_one,one_mul,show offsetAt (lap V θ n) x = minLength V θ n x from rfl,
    div_self a.returns.orbit.pos.ne',ofReal_one]

theorem ReturnRoom.second_exact (a : ReturnRoom V H F θ n x E u r K R d) :
    scaled (localReturn V θ n x) (complexReturn F θ (n+1) x) =
      fun w => -(backwardLength V θ n x:ℂ) +
        ((velocity V (delay θ (n+1)) x:ℝ):ℂ) *
          trajectory V F (minLength V θ n x) x (delay θ (n+1)) w := by
  funext w
  rw [scaled,return_length,a.taylor.return_identity a.returns.orbit.pos,
    offsetAt,backwardLength,← ofReal_neg,← neg_div,neg_sub]
end Herman
end
end ANNS.ChapterIII.Dynamics
