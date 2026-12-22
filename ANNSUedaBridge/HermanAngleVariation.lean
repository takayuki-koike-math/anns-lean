module

public import ANNSUedaBridge.HermanAngleFactors

/-! # ANNS III.3.11. A denominator estimate independent of the ratio of height to period. -/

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
theorem Spacious.weight_control (a : Spacious A d r) (i : z ∈ band 4) :
    d*‖discWeight A d z‖ ≤ A*‖1-discWeight A d z‖ := by
  have v := div_le_div_of_nonneg_right (a.exponent i) a.pos.le
  have p := (add_le_add_left v 1).trans (Real.add_one_le_exp _)
  have b := mul_le_mul_of_nonneg_right p (norm_nonneg (discWeight A d z))
  have j : Real.exp (2*Real.pi*(d+z.im)/A) * ‖discWeight A d z‖ = 1 := by
    rw [weight_norm,← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [j,add_mul,one_mul,div_mul_eq_mul_div] at b
  have h := (div_le_iff₀ a.pos).mp (le_sub_iff_add_le.mpr b)
  have e := norm_le_norm_sub_add (1:ℂ) (discWeight A d z)
  rw [norm_one] at e
  linarith only [h,mul_le_mul_of_nonneg_left e a.pos.le]

theorem Spacious.weight_ne (a : Spacious A d r) (i : z ∈ band 4) :
    1-discWeight A d z ≠ 0 := slitPlane_ne_zero (a.weight_slit i)

theorem angle_period (p : 0 < A) (z : ℂ) (d : ℝ) :
    discAngle A d (z+A) = discAngle A d z + 1 := by
  have e (w : ℂ) : periodExp A (w+A) = periodExp A w := by
    simpa using periodExp_period p w 1
  rw [discAngle,discAngle,neg_add,← sub_eq_add_neg,correctionAngle,correctionAngle,
    discWeight,discWeight,periodExp_sub_period p,e,add_div,div_self (ofReal_ne_zero.mpr p.ne')]
  unfold correctionAngle discWeight
  abel
end Herman
end
end ANNS.ChapterIII.Dynamics
