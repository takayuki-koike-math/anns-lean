module

public import ANNSUedaBridge.HermanLevelsGrid

/-! # ANNS III.3.11. The convergents in III.3.1 use the same Gauss tails as the strip estimates. -/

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
theorem alpha_range (h : Irrational θ) : alpha θ 0 ∈ Ioo (0:ℝ) 1 :=
  ⟨alpha_pos h _,alpha_lt _ _⟩

theorem tail_match (θ : ℝ) (n : ℕ) : (cf (alpha θ 0) n).r = alpha θ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cf,Convergents.step,alpha_succ]
    change Int.fract (cf (alpha θ 0) n).r⁻¹ = _
    rw [ih]

def delay (θ : ℝ) (n : ℕ) := den (alpha θ 0) n
def turns (θ : ℝ) (n : ℕ) := num (alpha θ 0) n
def signedError (θ : ℝ) (n : ℕ) := err (alpha θ 0) n

theorem delay_pos (h : Irrational θ) (n : ℕ) : 0 < delay θ n :=
  den_pos (irrational h 0) (alpha_range h) _

theorem delay_mono (h : Irrational θ) (n : ℕ) : delay θ n ≤ delay θ (n+1) := by
  rcases n with _|n
  · exact delay_pos h 1
  exact (den_lt (irrational h _) (alpha_range h) (Nat.succ_pos n)).le

theorem delay_reduced (h : Irrational θ) (n : ℕ) : IsCoprime (turns θ n) (delay θ n:ℤ) :=
  bezout (irrational h _) (alpha_range h) _

theorem signedError_ratio (h : Irrational θ) (n : ℕ) :
    signedError θ (n+1) = -(alpha θ (n+1)) * signedError θ n := by
  rw [signedError,error_ratio (irrational h _) (alpha_range h),tail_match,signedError]

theorem error_upper (h : Irrational θ) (n : ℕ) :
    |signedError θ n| < 1 / (delay θ (n+1):ℝ) :=
  error_bound (irrational h _) (alpha_range h) _
end Herman
end
end ANNS.ChapterIII.Dynamics
