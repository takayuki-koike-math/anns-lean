module

public import ANNSUedaBridge.HermanFractionUnivalent

/-! # ANNS III.3.11. The logarithmic factors on the central strip. -/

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
open Renormalization CircleKAM CircleDeg1Lift Complex
open scoped ComplexConjugate
variable {D A M d s t r u v R c L : ℝ} {V W : CircleDeg1Liftˣ} {F G J K B : ℂ → ℂ}
  {z w x y a b ξ ζ η μ : ℂ} {p q i j n k m : ℕ} {e : ℤ}
def discWeight (A d : ℝ) (z : ℂ) := (markRadius A d:ℂ)*periodExp A z
def correctionAngle (A d : ℝ) (z : ℂ) := angleLog (1-discWeight A d z)
def discAngle (A d : ℝ) (z : ℂ) :=
  z/A + correctionAngle A d (-z) - correctionAngle A d z

theorem periodExp_norm (A : ℝ) (z : ℂ) : ‖periodExp A z‖ = Real.exp (-2*Real.pi*z.im/A) := by
  rw [periodExp,turn_modulus,div_ofReal_im,mul_div_assoc]

theorem weight_norm (A d : ℝ) (z : ℂ) :
    ‖discWeight A d z‖ = Real.exp (-(2*Real.pi*(d+z.im)/A)) := by
  rw [discWeight,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (mark_pos _ _),
    periodExp_norm,markRadius,← Real.exp_add]
  congr 1
  ring

theorem Spacious.exponent (a : Spacious A d r) (i : z ∈ band 4) :
    d ≤ 2*Real.pi*(d+z.im) := by
  have u := (abs_le.mp (show |z.im| ≤ 4 from i)).1
  have b : 0 ≤ d+z.im := by linarith [a.tall]
  nlinarith only [a.tall,u,mul_le_mul_of_nonneg_right Real.pi_gt_three.le b]

theorem Spacious.weight_lt (a : Spacious A d r) (i : z ∈ band 4) :
    ‖discWeight A d z‖ < 1 := by
  rw [weight_norm,Real.exp_lt_one_iff]
  exact neg_neg_of_pos (div_pos (lt_of_lt_of_le a.height (a.exponent i)) a.pos)

theorem Spacious.weight_slit (a : Spacious A d r) (i : z ∈ band 4) :
    1-discWeight A d z ∈ slitPlane := by
  rw [mem_slitPlane_iff,sub_re,one_re]
  exact Or.inl (sub_pos.mpr ((re_le_norm _).trans_lt (a.weight_lt i)))
end Herman
end
end ANNS.ChapterIII.Dynamics
