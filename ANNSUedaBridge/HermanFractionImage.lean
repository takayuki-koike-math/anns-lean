module

public import ANNSUedaBridge.HermanFractionFormula

/-! # ANNS III.3.11. The holomorphic ratio on ordinary fibers is the exact quotient. -/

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
theorem discRatio_image (p : 1-a^2 ≠ 0) (q : 1-discTerm a μ w ≠ 0)
    (l : w ≠ 0) (e : 1+a*w ≠ 0) :
    discRatio a μ w * w = discShift a (μ * discBack a w) := by
  have u : discBack a w*(1+a*w) = w+a := div_mul_cancel₀ _ e
  have h : (1-a*(μ * discBack a w))*(1+a*w) = (1-discTerm a μ w)*(1-a^2) := by
    rw [ratio_denominator p,sub_mul,one_mul,← mul_assoc a,mul_assoc (a*μ),u]
  have t : 1-a*(μ*discBack a w) ≠ 0 := left_ne_zero_of_mul (ne_of_eq_of_ne h (mul_ne_zero q p))
  rw [discShift,eq_div_iff t]
  apply mul_right_cancel₀ e
  rw [mul_assoc _ (1-a*(μ*discBack a w)),h,discRatio,← mul_assoc,
    mul_right_comm _ w,div_mul_cancel₀ _ q,ratio_numerator p l,sub_mul,mul_assoc μ,u]

theorem PeriodData.ratio_image (h : PeriodData A d r F J) (i : InAnnulus r w)
    (e : w = discShift (markRadius A d) z) (t : 1 - (markRadius A d:ℂ)*z ≠ 0) :
    rotationRatio A d F J w * w =
      discShift (markRadius A d) (stepFactor A d F J w * z) := by
  obtain ⟨c,b⟩ := discBack_apply h.den_ne t
  rw [← e] at c b
  rw [rotationRatio,discRatio_image h.den_ne (term_den_ne (h.term_small w i.norm)) i.ne c,b]
end Herman
end
end ANNS.ChapterIII.Dynamics
