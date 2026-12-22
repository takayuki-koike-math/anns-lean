module

public import ANNSUedaBridge.HermanLevelsAngle

/-! # ANNS III.3.11. Forward and backward closest returns. -/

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
theorem signed_small (h : Irrational θ) (n : ℕ) :
    |(delay θ n:ℝ)*alpha θ 0 - turns θ n| < 1/(delay θ n:ℝ) := by
  apply (error_upper h n).trans_le
  apply one_div_le_one_div_of_le
  · exact_mod_cast delay_pos h n
  exact_mod_cast delay_mono h n

theorem signed_positive (h : Irrational θ) (k : ℕ) :
    0 < signedError θ (2*k) := by
  induction k with
  | zero =>
    simpa [signedError,err,den,num,cf] using alpha_pos h 0
  | succ k ih =>
    rw [Nat.mul_succ,signedError_ratio h (2*k+1),signedError_ratio h (2*k)]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (alpha_pos h _))
      (mul_neg_of_neg_of_pos (neg_neg_of_pos (alpha_pos h _)) ih)

theorem signed_limit (h : Irrational θ) : Tendsto (signedError θ) atTop (𝓝 0) :=
  error_tendsto (irrational h _) (alpha_range h)

def iterateShift (V : CircleDeg1Liftˣ) (k : ℕ) (p : ℤ) := rigid (-(p:ℝ)) * V^k

theorem iterateShift_apply (V : CircleDeg1Liftˣ) (k : ℕ) (p : ℤ) (x : ℝ) :
    (iterateShift V k p:CircleDeg1Lift) x = (V:CircleDeg1Lift)^[k] x - p := by
  rw [iterateShift,Units.val_mul,mul_apply,rigid_apply,Units.val_pow_eq_pow_val,coe_pow]
  abel

def lap (V : CircleDeg1Liftˣ) (θ : ℝ) (n : ℕ) :=
  iterateShift V (delay θ n) (turns θ n)
end Herman
end
end ANNS.ChapterIII.Dynamics
