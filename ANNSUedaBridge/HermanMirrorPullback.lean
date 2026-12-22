module

public import ANNSUedaBridge.HermanMirrorCompression

/-! # ANNS III.3.11. Local pullback in the original variables. -/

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
theorem MirrorRatio.compress (h : MirrorRatio F G (compress r (r*z)) a b) :
    MirrorRatio (compressed r F) (compressed r G) z a b := by
  refine ⟨h.direct,?_⟩
  have p := h.other
  rw [← compress_conj,map_mul,conj_ofReal] at p
  exact p

theorem RealCorrection.restore_pullback
    (p : RealCorrection r⁻¹ M (compressed r F) (compressed r G) P)
    (h : HasFDerivAt J (jac a b) (restore r P z))
    (l : MirrorRatio F G (compress r (restore r P z)) a b) :
    DifferentiableAt ℂ (J ∘ restore r P) z := by
  have t := p.pullback (z/r) _ _ _ (dilate_jac h) (l.compress.mul (r:ℂ))
  exact t.comp z (f:=fun w : ℂ => w/r) (differentiableAt_id.div_const _)

/-- Differential condition on the compressed vertical parameter.
No differentiability away from the point and its reflection is needed. -/
def CanStraighten (r : ℝ) (F G J : ℂ → ℂ) (z : ℂ) :=
  ∃ a b, HasFDerivAt J (jac a b) z ∧ MirrorRatio F G (compress r z) a b
end Herman
end
end ANNS.ChapterIII.Dynamics
