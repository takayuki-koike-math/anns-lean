module

public import ANNS.ChapterI.CircleSecondOrderEnergy

/-! # I.8.36 for general scalar second-order circle operators

If Re(a) is uniformly positive, `-a D² + b D + c` satisfies a Gårding
inequality in the actual L² norm and the first Fourier Sobolev norm.
All three coefficients may vary; the lower-order coefficients may be complex.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

theorem young_energy_bound (d : ℝ) (hd : 0 < d) (B X Y : ℝ) :
    B*X*Y ≤ (d/2)*Y^2+(B^2/(2*d))*X^2 := by
  calc
    B*X*Y ≤ (d^2*Y^2+B^2*X^2)/(2*d) :=
      (le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (d*Y-B*X)])
    _ = _ := by field_simp

theorem secondOrder_leading_ne (a b c : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) :
    ∀ x,(secondOrderCoefficients a b c (Fin.last 2)).val x ≠ 0 := by
  intro x hx
  have hx' : a.val x=0 := neg_eq_zero.mp hx
  have h := ha x
  rw [hx',Complex.zero_re] at h
  linarith

theorem scalar_secondOrder_garding (a b c : smoothCircle) {d : ℝ} (hd : 0 < d)
    (ha : ∀ x,d ≤ (a.val x).re) :
    ∃ cP CP : ℝ,0 < cP ∧ 0 < CP ∧ ∀ f : smoothCircle,
      cP*‖smoothFourierLM 1 f‖^2 ≤
        (inner ℂ (smoothL2 f) (smoothL2 (smoothOperator 2 (secondOrderCoefficients a b c) f))).re+
          CP*‖smoothL2 f‖^2 := by
  let B := ‖circleMultiplier (b+smoothDerivative 1 a)‖
  let C := ‖circleMultiplier c‖
  refine ⟨d/2,d/2+B^2/(2*d)+C+1,by positivity,by dsimp [C]; positivity,?_⟩
  intro f
  have hmain := smoothMultiplier_energy_lower a (smoothDerivative 1 f) d ha
  have hfirst := smoothMultiplier_inner_lower (b+smoothDerivative 1 a) f (smoothDerivative 1 f)
  have hzero := smoothMultiplier_inner_lower c f f
  have hy := young_energy_bound d hd B ‖smoothL2 f‖ ‖smoothL2 (smoothDerivative 1 f)‖
  rw [smoothSecondOrder_energy,smoothH1_norm_sq]
  change -(B*‖smoothL2 f‖*‖smoothL2 (smoothDerivative 1 f)‖) ≤ _ at hfirst
  change -(C*‖smoothL2 f‖*‖smoothL2 f‖) ≤ _ at hzero
  nlinarith [sq_nonneg ‖smoothL2 f‖]

end ANNS.CircleSobolev
