module

public import ANNSUedaBridge.HermanFractionRemoval

/-! # ANNS III.3.11. Numerator and denominator identities after a disc automorphism. -/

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
theorem discBack_apply (p : 1-a^2 ≠ 0) (q : 1-a*z ≠ 0) :
    1 + a * discShift a z ≠ 0 ∧ discBack a (discShift a z) = z := by
  have h : (1+a*discShift a z)*(1-a*z) = 1-a^2 := by
    rw [discShift,add_mul,mul_assoc a,div_mul_cancel₀ _ q]
    ring
  have u : 1+a*discShift a z ≠ 0 := left_ne_zero_of_mul (ne_of_eq_of_ne h p)
  refine ⟨u,?_⟩
  rw [discBack,div_eq_iff u]
  apply mul_right_cancel₀ q
  rw [mul_assoc z,h,discShift,add_mul,div_mul_cancel₀ _ q]
  ring

theorem ratio_numerator (p : 1-a^2 ≠ 0) (l : w ≠ 0) (μ : ℂ) :
    (μ + discTerm a μ w⁻¹) * w * (1-a^2) = μ*(w+a)-a*(1+a*w) := by
  rw [mul_right_comm,add_mul,discTerm_mul p]
  linear_combination (μ-1)*a * mul_inv_cancel₀ l

theorem ratio_denominator (p : 1-a^2 ≠ 0) (w μ : ℂ) :
    (1-discTerm a μ w)*(1-a^2) = (1+a*w) - a*μ*(w+a) := by
  rw [sub_mul,discTerm_mul p]
  ring
end Herman
end
end ANNS.ChapterIII.Dynamics
