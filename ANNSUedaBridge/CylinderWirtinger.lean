module

public import ANNSUedaBridge.CylinderLimits

/-! # ANNS III.3.12. The real derivative in Wirtinger coordinates. -/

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


open scoped ComplexConjugate

/-- The real-linear map h ↦ a h + b conj h. -/
def jac (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem jac_apply (a b u : ℂ) : jac a b u = a*u + b*conj u := rfl

theorem jac_le (a b : ℂ) : ‖jac a b‖ ≤ ‖a‖ + ‖b‖ := by
  apply (jac a b).opNorm_le_bound (by positivity)
  intro x
  rw [jac_apply,add_mul]
  exact (norm_add_le _ _).trans_eq (by rw [norm_mul,norm_mul,Complex.norm_conj])

theorem jac_add (a b c d : ℂ) : jac (a+c) (b+d) = jac a b + jac c d := by
  ext1 x
  rw [add_apply,jac_apply,jac_apply,jac_apply]
  ring

theorem jac_continuous : Continuous (fun p : ℂ × ℂ => jac p.1 p.2) := by
  unfold jac
  fun_prop

theorem jac_cartesian {D : ℂ →L[ℝ] ℂ} {a b : ℂ} (hr : D 1 = a+b)
    (hi : D Complex.I = Complex.I*(a-b)) : D = jac a b := by
  ext1 x
  rw [jac_apply]
  have hx : x = x.re • (1:ℂ) + x.im • Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im x).symm
  conv_lhs => rw [hx,map_add,map_smul,map_smul,hr,hi]
  rw [Complex.real_smul,Complex.real_smul]
  have hc : conj x = x.re - x.im * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  conv_rhs => lhs; rhs; rw [← Complex.re_add_im x]
  ring

theorem jac_prod {a b : ℂ} (hf : HasDerivAt f a z.re) (hg : HasDerivAt g b z.im)
    (u v : ℂ) (hx : g z.im * a = u+v)
    (hy : f z.re * b = Complex.I*(u-v)) :
    HasFDerivAt (fun w : ℂ => f w.re * g w.im) (jac u v) z := by
  have h := (hf.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).mul
    (hg.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  refine h.congr_fderiv ?_
  apply jac_cartesian
  · simpa using hx
  · simpa using hy

end Renormalization
end
end ANNS.ChapterIII.Dynamics
