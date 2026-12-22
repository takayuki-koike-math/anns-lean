module

public import ANNSUedaBridge.HermanFractionDefect

/-! # ANNS III.3.11. Continuity estimate independent of how the multiplier is filled in at the two marks. -/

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
theorem PeriodData.ratio_bound (a : PeriodData A d r F J) (i : InAnnulus r w) :
    ‖rotationRatio A d F J w-1‖ ≤
      (40/(1-markRadius A d ^ 2)) * ‖defect (markRadius A d) w‖ := by
  have p := a.term_small w i.norm
  have t := congrArg norm (discRatio_sub a.den_ne (term_den_ne p) i.ne)
  rw [norm_mul,norm_mul,norm_mul,a.den_norm] at t
  have e : ‖stepFactor A d F J w-1‖ ≤ 20 :=
    (le_mul_of_one_le_left (norm_nonneg _) a.long.le).trans (a.factor_change w)
  rw [rotationRatio,div_mul_eq_mul_div,le_div_iff₀ a.mark_square]
  have h := term_den_bound p
  have b := a.mark_square
  have j := mul_le_mul_of_nonneg_left h (mul_nonneg
    (norm_nonneg (discRatio (markRadius A d) (stepFactor A d F J w) w - 1)) b.le)
  linarith only [t,j,mul_le_mul_of_nonneg_right e (norm_nonneg (defect (markRadius A d) w))]

theorem PeriodData.ratio_at_mark (a : PeriodData A d r F J) (i : InAnnulus r w)
    (m : ¬ offMarks (markRadius A d) w) : rotationRatio A d F J w = 1 := by
  have t := a.ratio_bound i
  rw [defect_zero m i.ne,norm_zero,mul_zero] at t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp t)
end Herman
end
end ANNS.ChapterIII.Dynamics
