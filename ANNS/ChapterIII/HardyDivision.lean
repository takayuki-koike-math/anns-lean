module

public import ANNS.ChapterIII.HardyTailCompletion
public import ANNS.ChapterIII.HardyFixedPoint

/-! # ANNS III.1.28. A quantitative version of the division step on the cylinder -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 420000

namespace ANNS.ChapterIII.Hardy

open Filter Set Metric
open scoped Topology NNReal Classical
open Oka.Preparation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {K U : Set E} {r ρ : ℝ} {f g : E × W Unit → ℂ}

open UniformSpace
variable [CompactSpace ↥(closure U)] {hr : 0 < r} [FiniteDimensional ℂ E]
    {κ : ℝ≥0} {b : E × W Unit → ℂ}

/-- The predicted Lipschitz constant with the original supremum estimate. -/
theorem division_bound (n : ℕ) (hb : RegularOn (closure U) r b)
    (h : ∀ p ∈ U ×ˢ ball 0 r, ‖b p‖ ≤ r^n * κ)
    (x : X (closure U) Unit hr) :
    ‖QX n ((multiply hr hb).completion x)‖ ≤ (κ : ℝ) * ‖x‖ := by
  refine (formula_119 n _).trans ?_
  have h₁ := formula_118 hb (mul_nonneg (pow_nonneg hr.le n) κ.coe_nonneg) h x
  refine (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr (pow_nonneg hr.le n))).trans_eq ?_
  rw [mul_assoc,inv_mul_cancel_left₀ (pow_ne_zero n hr.ne')]

/-- For a normalized divisor w^n - b, iteration gives the quotient, with a norm bound.
Uniqueness is in X on the fixed domain, before the passage to germs. -/
theorem division_X (n : ℕ) (hb : RegularOn (closure U) r b)
    (hκ : κ < 1) (h : ∀ p ∈ U ×ˢ ball 0 r, ‖b p‖ ≤ r^n * κ)
    (g : X (closure U) Unit hr) :
    ∃ x, QX n (g - (MX n x - (multiply hr hb).completion x)) = 0 ∧
      (∀ y, QX n (g - (MX n y - (multiply hr hb).completion y)) = 0 → y = x) ∧
      (∀ y, Tendsto (fun k : ℕ ↦ (quotientStep (𝕜 := ℂ) (V := X (closure U) Unit hr) (QX (K := closure U) (hr := hr) n)
        (multiply hr hb).completion g)^[k] y) atTop (𝓝 x)) ∧
      ‖x‖ ≤ ‖QX n g‖ / (1 - (κ : ℝ)) :=
  division_fixed_point (𝕜 := ℂ) (V := X (closure U) Unit hr) (QX (K := closure U) (hr := hr) n) (MX (K := closure U) (hr := hr) n)
    (multiply hr hb).completion g (fun x ↦ (decomposition_X n x).2) hκ
      (division_bound n hb h)

end ANNS.ChapterIII.Hardy
