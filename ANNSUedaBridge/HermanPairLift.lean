module

public import ANNSUedaBridge.HermanPairRebase

/-! # ANNS III.3.11. The two real returns in the same complex coordinate. -/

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
variable {B : ℂ → ℂ} {A : ℝ ≃o ℝ} {ε : ℝ}
def localReturn (V : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x : ℝ) := rebase (lap V θ n) x
def complexReturn (F : ℂ → ℂ) (θ : ℝ) (n : ℕ) (x : ℝ) (w : ℂ) :=
  F^[delay θ n] (x+w) - turns θ n - x

theorem localReturn_apply (V : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x a : ℝ) :
    (localReturn V θ n x:CircleDeg1Lift) a =
      (V:CircleDeg1Lift)^[delay θ n] (x+a) - turns θ n - x := by
  rw [localReturn,rebase_apply,lap,iterateShift_apply]

theorem return_length (V : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) (x : ℝ) :
    firstLength (localReturn V θ n x) = minLength V θ n x := by
  rw [firstLength,stride,sub_zero,localReturn,rebase_apply,add_zero]
  rfl

theorem BandLift.iterate_axis (a : BandLift V F r) (i : ℕ) (x : ℝ) :
    F^[i] x = (((V:CircleDeg1Lift)^[i] x:ℝ):ℂ) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply',ih,a.axis,iterate_succ_apply']

theorem BandLift.return_axis (a : BandLift V F r) (θ : ℝ) (n : ℕ) (x y : ℝ) :
    complexReturn F θ n x y = ((localReturn V θ n x:CircleDeg1Lift) y : ℂ) := by
  rw [complexReturn,← ofReal_add,a.iterate_axis,localReturn_apply]
  rw [ofReal_sub,ofReal_sub,ofReal_intCast]
end Herman
end
end ANNS.ChapterIII.Dynamics
