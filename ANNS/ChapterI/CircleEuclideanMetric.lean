module

public import ANNS.ChapterI.CircleUnitaryModel

/-! # The Euclidean circle metric in the angle coordinate

The derivative of the genuine parametrization has norm one. Consequently
the pulled-back real metric is `v*w` and its arclength density is one,
justifying the `dθ` measure used in the Fourier norm of ANNS I.8.25.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function MeasureTheory Complex
open scoped ContDiff Manifold

namespace ANNS.CircleStandard

def angleCurve (t : ℝ) : ℂ := Circle.exp t

theorem angleCurve_hasDerivAt (t : ℝ) :
    HasDerivAt angleCurve (angleCurve t*Complex.I) t := by
  have h : HasDerivAt (fun x : ℝ ↦ (x : ℂ)*Complex.I) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
  simpa only [angleCurve,Circle.coe_exp] using! h.cexp

theorem angleCurve_deriv (t : ℝ) : deriv angleCurve t=angleCurve t*Complex.I :=
  (angleCurve_hasDerivAt t).deriv

theorem angleCurve_deriv_norm (t : ℝ) : ‖deriv angleCurve t‖=1 := by
  rw [angleCurve_deriv,norm_mul,angleCurve,Circle.norm_coe,Complex.norm_I,one_mul]

theorem angleCurve_pullback_metric (t v w : ℝ) :
    inner ℝ (v • deriv angleCurve t) (w • deriv angleCurve t)=v*w := by
  rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,angleCurve_deriv_norm]
  ring

theorem angleCurve_arclength_density (t : ℝ) :
    Real.sqrt (inner ℝ (deriv angleCurve t) (deriv angleCurve t))=1 := by
  rw [real_inner_self_eq_norm_sq,angleCurve_deriv_norm]
  norm_num

theorem angleCurve_arclength_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b,f t*‖deriv angleCurve t‖)=∫ t in a..b,f t := by
  simp only [angleCurve_deriv_norm,mul_one]

end ANNS.CircleStandard
