module

public import ANNSUedaBridge.HermanScaleMultiplier

/-! # ANNS III.3.11. The two perturbation terms in the transformed quotient. -/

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
def discTerm (a μ w : ℂ) := (μ-1)*a*(w+a)/(1-a^2)
def discRatio (a μ w : ℂ) := (μ + discTerm a μ w⁻¹)/(1-discTerm a μ w)

def rotationRatio (A d : ℝ) (F J : ℂ → ℂ) (w : ℂ) :=
  discRatio (markRadius A d) (stepFactor A d F J w) w

theorem Spacious.den_ne (h : Spacious A d r) : 1 - (markRadius A d:ℂ)^2 ≠ 0 := by
  rw [← ofReal_pow,← ofReal_one,← ofReal_sub]
  exact ofReal_ne_zero.mpr h.mark_square.ne'

theorem Spacious.den_norm (h : Spacious A d r) :
    ‖1 - (markRadius A d:ℂ)^2‖ = 1-markRadius A d^2 := by
  rw [← ofReal_pow,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
    abs_of_pos h.mark_square]

theorem PeriodData.term_small (h : PeriodData A d r F J) (w : ℂ) (p : ‖z‖ ≤ bandRadius r) :
    ‖discTerm (markRadius A d) (stepFactor A d F J w) z‖ ≤ 1/1000 := by
  rw [discTerm,norm_div,h.den_norm,div_le_iff₀ h.mark_square,one_div,
    inv_mul_eq_div]
  exact h.product_small p (by linarith only [h.factor_change w,margin_one h.pos])
end Herman
end
end ANNS.ChapterIII.Dynamics
