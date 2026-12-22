module

public import ANNSUedaBridge.HermanMirrorSystem

/-! # ANNS III.3.11. Back to the original scale. -/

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
open scoped ComplexConjugate NNReal
variable {A M N r u v : ℝ} {z w a b c d : ℂ} {F G H J U V : ℂ → ℂ} {P : ℂ ≃ₜ ℂ}
theorem RealCorrection.back (p : RealCorrection A M F G P) (z : ℂ) :
    ‖P.symm z-z‖ ≤ 8*M := by
  have t := p.near (P.symm z)
  rw [P.apply_symm_apply,norm_sub_rev] at t
  exact t

theorem RealCorrection.back_shift (p : RealCorrection A M F G P) (z : ℂ) :
    P.symm (z + A) = P.symm z + A := by
  apply P.injective
  rw [P.apply_symm_apply,p.shift,P.apply_symm_apply]

theorem RealCorrection.back_mirror (p : RealCorrection A M F G P) (z : ℂ) :
    P.symm (conj z) = conj (P.symm z) := by
  apply P.injective
  rw [P.apply_symm_apply,p.mirror,P.apply_symm_apply]

def restore (r : ℝ) (P : ℂ ≃ₜ ℂ) (z : ℂ) := (r:ℂ)*P.symm (z/r)

theorem RealCorrection.restore_near (p : RealCorrection r⁻¹ M F G P)
    (s : 0 < r) (z : ℂ) : ‖restore r P z-z‖ ≤ r*(8*M) := by
  rw [restore,show (r:ℂ)*P.symm (z/r) - z = r*(P.symm (z/r) - z/r) by
    rw [mul_sub,mul_div_cancel₀ _ (ofReal_ne_zero.mpr s.ne')],norm_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos s]
  exact mul_le_mul_of_nonneg_left (p.back _) s.le
end Herman
end
end ANNS.ChapterIII.Dynamics
