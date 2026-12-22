module

public import ANNSUedaBridge.HermanFractionRegular

/-! # ANNS III.3.11. A factorization vanishing at both exceptional values. -/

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
def defect (a w : ℂ) := (w+a)*(w⁻¹+a)

theorem discTerm_mul (p : 1-a^2 ≠ 0) (μ w : ℂ) :
    discTerm a μ w * (1-a^2) = (μ-1)*a*(w+a) :=
  div_mul_cancel₀ _ p

theorem discRatio_sub (p : 1-a^2 ≠ 0) (q : 1-discTerm a μ w ≠ 0) (l : w ≠ 0) :
    (discRatio a μ w-1)*(1-discTerm a μ w)*(1-a^2) = (μ-1)*defect a w := by
  rw [discRatio,sub_mul,div_mul_cancel₀ _ q,one_mul,sub_mul,add_mul,
    sub_mul,discTerm_mul p,discTerm_mul p,defect]
  linear_combination (1-μ)*mul_inv_cancel₀ l

theorem defect_zero (p : ¬ offMarks a w) (h : w ≠ 0) : defect a w = 0 := by
  rw [defect]
  rcases eq_or_ne (w+a) 0 with k|k
  · rw [k,zero_mul]
  have e : 1+a*w = 0 := Classical.byContradiction (fun q => p ⟨k,q⟩)
  rw [show w⁻¹+a = (1+a*w)/w by rw [add_div,one_div,mul_div_cancel_right₀ _ h],
    e,zero_div,mul_zero]
end Herman
end
end ANNS.ChapterIII.Dynamics
