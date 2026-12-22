module

public import ANNS.ChapterIII.BumpCutoff
public import ANNS.ChapterIII.LeviChange
public import ANNS.ChapterIII.LeviScalar

/-! # ANNS III.2.158. The exponential change of defining function and (206) -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1280000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}
open Hypersurface
variable {t r : ℝ}

/-- The rank-one summand in (206). -/
def normalTerm (f : H n → ℝ) (x z : H n) :=
  ((fderiv ℝ f x z)^2 + (fderiv ℝ f x (Complex.I • z))^2) / 4

theorem normalTerm_nonneg (f : H n → ℝ) (x z : H n) : 0 ≤ normalTerm f x z :=
  div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num)

theorem normalTerm_zero (a : ContDiffAt ℝ 2 f x) (z : H n) :
    normalTerm f x z = 0 ↔ z ∈ tangent f x := by
  rw [formula_102 (a.differentiableAt (by norm_num))]
  unfold normalTerm
  constructor
  · intro h
    constructor <;> nlinarith [sq_nonneg (fderiv ℝ f x z),
      sq_nonneg (fderiv ℝ f x (Complex.I • z))]
  rintro ⟨h,k⟩
  rw [h,k]
  norm_num

def raise (t s : ℝ) : ℝ := (Real.exp (t*s) - 1) / t

theorem raise_smooth (t : ℝ) {k : ℕ∞ω} : ContDiff ℝ k (raise t) := by
  unfold raise
  fun_prop

theorem raise_negative (h : 0 < t) (s : ℝ) : raise t s < 0 ↔ s < 0 := by
  rw [raise,div_lt_iff₀ h,zero_mul,sub_neg,Real.exp_lt_one_iff,← mul_zero t,mul_lt_mul_iff_right₀ h,mul_zero]

theorem raise_zero (h : 0 < t) (s : ℝ) : raise t s = 0 ↔ s = 0 := by
  simp [raise,div_eq_zero_iff,h.ne',sub_eq_zero,Real.exp_eq_one_iff]

theorem raise_deriv (h : 0 < t) (s : ℝ) : HasDerivAt (raise t) (Real.exp (t*s)) s := by
  simpa only [raise,mul_one,mul_div_cancel_right₀ _ h.ne'] using!
    ((((hasDerivAt_id' s).const_mul t).exp.sub_const 1).div_const t)

theorem raise_second (h : 0 < t) (s : ℝ) :
    deriv (deriv (raise t)) s = Real.exp (t*s) * t := by
  rw [show deriv (raise t) = fun y => Real.exp (t*y) from funext fun y => (raise_deriv h y).deriv]
  simpa only [mul_one] using ((hasDerivAt_id' s).const_mul t).exp.deriv

/-- The scalar chain rule in the notation of (206), at arbitrary points. -/
theorem formula_206 (a : ContDiffAt ℝ 2 f x) (h : 0 < t) (z : H n) :
    Chain.quad (raise t ∘ f) x z =
      Real.exp (t * f x) * (Chain.quad f x z + t * normalTerm f x z) := by
  have d : ContDiffAt ℝ 2 (raise t) (f x) := (raise_smooth _).contDiffAt
  rw [Chain.quad_comp d a,Chain.outer,hessian_real_apply d,hessian_real_apply d,
    raise_second h,(raise_deriv h _).hasFDerivAt.fderiv]
  simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul,normalTerm]
  ring

theorem raised_derivative (a : ContDiffAt ℝ 2 f x) (i : f x = 0) (h : 0 < t) :
    fderiv ℝ (raise t ∘ f) x = fderiv ℝ f x := by
  rw [fderiv_comp _ (raise_deriv h _).differentiableAt (a.differentiableAt (by norm_num)),
    (raise_deriv h _).hasFDerivAt.fderiv,i]
  ext u
  simp

end ANNS.ChapterIII.Bumping.Support


