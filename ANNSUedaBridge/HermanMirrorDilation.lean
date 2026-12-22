module

public import ANNSUedaBridge.HermanMirrorInverse

/-! # ANNS III.3.11. The seam relation and the differential under a real dilation. -/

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
theorem RealCorrection.restore_shift (p : RealCorrection r⁻¹ M F G P)
    (s : 0 < r) (z : ℂ) : restore r P (z+1) = restore r P z + 1 := by
  rw [restore,restore,add_div,one_div,← ofReal_inv,p.back_shift,
    ofReal_inv,mul_add,mul_inv_cancel₀ (ofReal_ne_zero.mpr s.ne')]

theorem RealCorrection.restore_mirror (p : RealCorrection r⁻¹ M F G P) (z : ℂ) :
    restore r P (conj z) = conj (restore r P z) := by
  rw [restore,restore,map_mul,conj_ofReal,← p.back_mirror,map_div₀ (starRingEnd ℂ),conj_ofReal]

theorem dilate_jac (h : HasFDerivAt J (jac a b) ((r:ℂ)*z)) :
    HasFDerivAt (fun w : ℂ => J (r*w)) (jac (r*a) (r*b)) z := by
  refine (h.comp z ((hasFDerivAt_id (𝕜:=ℝ) z).const_smul (r:ℂ))).congr_fderiv ?_
  ext1 w
  change jac a b ((r:ℂ)*w) = jac _ _ w
  rw [jac_apply,jac_apply,map_mul,conj_ofReal]
  ring

theorem MirrorRatio.mul (h : MirrorRatio F G z a b) (c : ℂ) :
    MirrorRatio F G z (c*a) (c*b) :=
  ⟨by rw [mul_assoc,h.direct,mul_assoc],by rw [map_mul,map_mul,mul_assoc,h.other,mul_assoc]⟩
end Herman
end
end ANNS.ChapterIII.Dynamics
