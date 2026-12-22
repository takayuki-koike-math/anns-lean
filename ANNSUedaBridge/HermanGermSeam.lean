module

public import ANNSUedaBridge.HermanGermAxis

/-! # ANNS III.3.11. The exact transition on the original scale. -/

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
open Renormalization Complex
open scoped ComplexConjugate
variable {A M N H R x y s r d u t c L : ℝ} {z w a b : ℂ}
  {U V F G J B K : ℂ → ℂ} {f g h : ℝ → ℂ} {P : ℂ ≃ₜ ℂ}
variable {T W : CircleDeg1Liftˣ} {b₁ b₂ : ℝ → ℝ} {δ : ℝ}
theorem Welded.germ_seam (h : Welded δ⁻¹ 5 (germScale δ F) J)
    (p : 0 < δ) (i : |x| < δ/16) :
    germAxis δ J (x+1) = germAxis δ J x + 1 + (F (germAxis δ J x)).re := by
  have a : |x/δ| < 1/16 := by
    rw [abs_div,abs_of_pos p,div_lt_iff₀ p]
    linarith
  have k := h.seam (↑(x/δ:ℝ)) a (by norm_num)
  have e : (germAxis δ J x:ℂ) = δ*J (↑(x/δ:ℝ)) := by
    rw [germAxis,ofReal_mul,h.real]
  have t : (germAxis δ J (x+1):ℂ) = germAxis δ J x + 1 + F (germAxis δ J x) := by
    rw [e,germAxis,ofReal_mul,h.real,add_div,one_div,ofReal_add,k,germScale,ofReal_inv]
    have n := ofReal_ne_zero.mpr p.ne'
    rw [mul_add,mul_add,mul_inv_cancel₀ n,mul_div_cancel₀ _ n]
  simpa using congrArg re t
end Herman
end
end ANNS.ChapterIII.Dynamics
