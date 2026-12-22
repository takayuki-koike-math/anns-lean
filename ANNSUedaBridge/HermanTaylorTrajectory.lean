module

public import ANNSUedaBridge.HermanTaylorError

/-! # ANNS III.3.11. The running quadratic term equals half the scaled nonlinearity. -/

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
def trajectory (V : CircleDeg1Liftˣ) (F : ℂ → ℂ) (t x : ℝ) : ℕ → ℂ → ℂ
  | 0 => id
  | j+1 => localStep V F ((V:CircleDeg1Lift)^[j] x) (localScale V t x j) ∘
      trajectory V F t x j

def halfBend (V : CircleDeg1Liftˣ) (t x : ℝ) (j : ℕ) := bend V j t x / 2

theorem halfBend_step (p : SmoothPair V) (t x : ℝ) (j : ℕ) :
    halfBend V t x (j+1) = halfBend V t x j +
      quadraticJet V ((V:CircleDeg1Lift)^[j] x) (localScale V t x j) := by
  rw [halfBend,bend_next p,add_div]
  rfl

theorem FlatOrbit.half (d : FlatOrbit V k t E u) (x : ℝ) (h : j ≤ k) :
    |halfBend V t x j| ≤ u := by
  rw [halfBend,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  linarith [d.flat j h x,d.small]

theorem localStep_identity (d : TaylorControl V F r K) (x : ℝ) (o : 0 < s) (w : ℂ) :
    F (x+s*w) = ((V:CircleDeg1Lift) x:ℂ) +
      ↑(s * deriv (V:CircleDeg1Lift) x) * localStep V F x s w := by
  rw [localStep,perSlope,ofReal_mul,d.lift.axis]
  have h := ofReal_ne_zero.mpr (d.smooth.pos x).ne'
  have j := ofReal_ne_zero.mpr o.ne'
  field_simp
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
