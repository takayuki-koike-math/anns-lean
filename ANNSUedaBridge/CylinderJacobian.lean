module

public import ANNSUedaBridge.CylinderSystem

/-! # ANNS III.3.12. Invertible real Jacobians and the complex chain rule. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
namespace Renormalization
variable {A B K C M N r R a b c k s t x y : ℝ} {i j n m : ℤ}
  {z w u : ℂ} {f g h : ℝ → ℂ} {F G H : ℂ → ℂ}
open MeasureTheory
variable {W V : ℝ → ℝ} {ι : Type*} {P Q : ι → ℂ → ℂ}


open scoped ComplexConjugate

theorem jac_equiv {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    ∃ L : ℂ ≃L[ℝ] ℂ, (L : ℂ →L[ℝ] ℂ) = jac a b := by
  let T := jac a b
  have hinj : LinearMap.ker T.toLinearMap = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    change jac a b w = 0 at hw
    rw [jac_apply,← neg_eq_iff_add_eq_zero] at hw
    have he := congrArg norm hw
    rw [norm_neg,norm_mul,norm_mul,Complex.norm_conj] at he
    exact by_contra fun hn => (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr hn)).ne he.symm
  have hsur : LinearMap.range T.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr
    (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hinj))
  exact ⟨ContinuousLinearEquiv.ofBijective T hinj hsur,rfl⟩

theorem scalar_derivative {a : ℂ} (h : HasFDerivAt F (jac a 0) z) :
    HasDerivAt F a z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at h
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simpa only [jac_apply,zero_mul,add_zero,smul_eq_mul,mul_comm a] using h

/-- If two real derivatives have the same ratio of Wirtinger coefficients,
using the first map as coordinate makes the second map holomorphic. -/
theorem straighten {P : ℂ ≃ₜ ℂ} {a b c d : ℂ} (ha : ‖b‖ < ‖a‖)
    (hp : HasFDerivAt P (jac a b) (P.symm z))
    (hf : HasFDerivAt F (jac c d) (P.symm z)) (he : c*b = d*a) :
    HasDerivAt (F ∘ P.symm) (c/a) z := by
  obtain ⟨L,hL⟩ := jac_equiv ha
  rw [← hL] at hp
  have hd := HasFDerivAt.of_local_left_inverse P.symm.continuous.continuousAt hp
    (Eventually.of_forall P.apply_symm_apply)
  apply scalar_derivative
  refine (hf.comp z hd).congr_fderiv ?_
  have hn := norm_pos_iff.mp ((norm_nonneg _).trans_lt ha)
  ext1 w
  have ht : w = a * L.symm w + b * conj (L.symm w) := by
    rw [← jac_apply,← hL]
    exact (L.apply_symm_apply _).symm
  rw [ContinuousLinearMap.comp_apply,jac_apply,jac_apply,zero_mul,add_zero]
  change c * L.symm w + d * conj (L.symm w) = c/a * w
  conv_rhs => rhs; rw [ht]
  field_simp
  linear_combination -(conj (L.symm w)) * he

end Renormalization
end
end ANNS.ChapterIII.Dynamics
