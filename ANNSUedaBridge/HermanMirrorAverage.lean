module

public import ANNSUedaBridge.HermanMirrorImage

/-! # ANNS III.3.11. Symmetrization preserves small Lipschitz constants. -/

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
theorem balance_diff (h : ∀ z, HasFDerivAt H (jac (G z) (F z)) z) (z : ℂ) :
    HasFDerivAt (balance H) (jac (balance G z) (balance F z)) z := by
  have e := (h z).add (imageConj_diff (z:=z) (h (conj z)))
  refine (e.const_smul (1/2:ℂ)).congr_fderiv ?_
  ext1 w
  simp [balance,imageConj,jac_apply]
  ring

theorem balance_lip (h : LipschitzWith (1/2) H) :
    LipschitzWith (1/2) (balance H) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  have a := h.dist_le_mul x y
  have b := h.dist_le_mul (conj x) (conj y)
  rw [dist_eq_norm,dist_eq_norm] at a b ⊢
  rw [← map_sub,norm_conj] at b
  rw [balance,balance,← mul_sub,add_sub_add_comm,imageConj,imageConj,
    ← map_sub,norm_mul,norm_div,norm_one,norm_ofNat]
  have t := norm_add_le (H x - H y) (conj (H (conj x) - H (conj y)))
  rw [norm_conj] at t
  linarith only [a,b,t]
end Herman
end
end ANNS.ChapterIII.Dynamics
