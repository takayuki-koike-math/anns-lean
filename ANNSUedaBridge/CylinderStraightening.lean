module

public import ANNSUedaBridge.CylinderCoordinates

/-! # ANNS III.3.12. A global change of variables making compatible maps holomorphic. -/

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


/-- A coordinate on the cylinder with a prescribed differential ratio. -/
structure Straightens (A M : ℝ) (F G : ℂ → ℂ) (P : ℂ ≃ₜ ℂ) : Prop where
  near : ∀ z : ℂ, ‖P z-z‖ ≤ 8*M
  shift : ∀ z : ℂ, P (z + A) = P z + A
  limit : ∃ c : ℂ, Tendsto (fun z => P z-z) topEnd (𝓝 c)
  pullback : ∀ (z : ℂ) (χ : ℂ → ℂ) (a b : ℂ), HasFDerivAt χ (jac a b) (P.symm z) →
    a * F (P.symm z) = b * (1 + G (P.symm z)) → DifferentiableAt ℂ (χ ∘ P.symm) z

theorem add_nonzero (h : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro e
  rw [← neg_eq_iff_add_eq_zero] at e
  rw [← e,norm_neg,norm_one] at h
  exact lt_irrefl _ h

/-- A small coefficient version of the change to isothermal coordinates.
The constants do not depend on the circumference. -/
theorem straighten_cylinder (hA : 0 < A) (d : Source A M F) (e : Source A M G)
    (hm : M ≤ 1/16) : ∃ P, Straightens A M F G P := by
  obtain ⟨p,q,H,h,t⟩ := system hA d e (by linarith)
  obtain ⟨P,hP⟩ := h.coordinates (by linarith)
  have he : (fun z => P z - z) = H := funext fun z => by rw [hP,add_sub_cancel_left]
  refine ⟨P,fun z => ?_,fun z => ?_,he.symm ▸ h.limit,?_⟩
  · rw [hP,add_sub_cancel_left]
    exact (h.bound _).trans_eq (by ring)
  · rw [hP,hP,h.period z,add_right_comm]
  intro z χ a b hc hc'
  let w := P.symm z
  have hp : HasFDerivAt P (jac (1 + q w) (p w)) w := by
    have hi : HasFDerivAt id (jac 1 0) w := by
      refine (hasFDerivAt_id _).congr_fderiv ?_
      ext1 x
      simp [jac_apply]
    have u := hi.add (h.diff w)
    rw [← jac_add,zero_add] at u
    exact u.congr_of_eventuallyEq (Eventually.of_forall hP)
  have hj : ‖p w‖ < ‖1 + q w‖ := by
    have hv := norm_sub_le (1 + q w) (q w)
    rw [add_sub_cancel_right,norm_one] at hv
    linarith only [hv,h.in_bound w,h.out_bound w,hm]
  have hn := add_nonzero ((e.bound envelope_le w).trans_lt (by linarith))
  apply (straighten hj hp hc ?_).differentiableAt
  apply mul_right_cancel₀ hn
  change a * F w = b * (1+G w) at hc'
  linear_combination a * (t w) + (1+q w) * hc'

end Renormalization
end
end ANNS.ChapterIII.Dynamics
