module

public import ANNS.ChapterI.EuclideanHodgeCoefficients

/-! # The scalar Euclidean Hodge Laplacian, following Appendix I.8.59

Starting with the determinant/contraction Hodge stars, the operator is
`(-1)^(n+1) * d *` on one-forms in real dimension `n+1`. Its composition
with the actual exterior derivative of a function is minus the trace of
the second Frechet derivative. No differential-operator identity is assumed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Function Set ContinuousAlternatingMap
open scoped ContDiff

namespace ANNS.EuclideanHodge
open BoxFormStokes

variable (n : ℕ)

def codifferentialOne (η : Model n → Model n [⋀^Fin 1]→L[ℝ] ℂ)
    (x : Model n) : Model n [⋀^Fin 0]→L[ℝ] ℂ :=
  ((-1 : ℤ)^(n+1)) • starTop n (extDeriv (fun y ↦ starOne n (η y)) x)

theorem codifferentialOne_coefficient {η : Model n → Model n [⋀^Fin 1]→L[ℝ] ℂ}
    {x : Model n} (hη : DifferentiableAt ℝ η x) (v : Fin 0 → Model n) :
    codifferentialOne n η x v=
      -∑ i,oneCoefficient n i (fderiv ℝ η x (frame n i)) := by
  have hd : fderiv ℝ (fun y ↦ starOne n (η y)) x=
      ((starOne n).restrictScalars ℝ).comp (fderiv ℝ η x) := by
    exact (((starOne n).restrictScalars ℝ).hasFDerivAt.comp x hη.hasFDerivAt).fderiv
  change ((-1 : ℤ)^(n+1)) •
    extDeriv (fun y ↦ starOne n (η y)) x (frame n)=_
  rw [extDeriv_coefficient,hd]
  change ((-1 : ℤ)^(n+1)) •
    (∑ i,faceCoefficient n i (starOne n (fderiv ℝ η x (frame n i))))=_
  simp_rw [starOne_faceCoefficient]
  rw [← Finset.smul_sum,smul_smul]
  have hs : (-1 : ℤ)^(n+1)*(-1 : ℤ)^n = -1 := by
    rw [pow_succ]
    calc (-1 : ℤ)^n*(-1)*(-1)^n = -((-1)^n*(-1)^n) := by ring
         _ = -1 := by simp [← mul_pow]
  rw [hs,neg_one_zsmul]

def functionForm (f : Model n → ℂ) (x : Model n) : Model n [⋀^Fin 0]→L[ℝ] ℂ :=
  constOfIsEmpty ℝ (Model n) (Fin 0) (f x)

theorem differential_function (f : Model n → ℂ) (x : Model n) :
    extDeriv (functionForm n f) x=ofSubsingleton ℝ (Model n) ℂ (0 : Fin 1) (fderiv ℝ f x) :=
  extDeriv_constOfIsEmpty f x

theorem oneCoefficient_differential (f : Model n → ℂ) (x : Model n) (i : Fin (n+1)) :
    oneCoefficient n i (extDeriv (functionForm n f) x)=fderiv ℝ f x (frame n i) := by
  rw [differential_function]
  rfl

theorem hodge_laplacian_function (f : Model n → ℂ) {x : Model n}
    (hf : ContDiffAt ℝ 2 f x) (v : Fin 0 → Model n) :
    codifferentialOne n (extDeriv (functionForm n f)) x v=
      -∑ i,fderiv ℝ (fun y ↦ fderiv ℝ f y (frame n i)) x (frame n i) := by
  have hd : DifferentiableAt ℝ (extDeriv (functionForm n f)) x := by
    have hh := hf.fderiv_right (by norm_num : (1 : ℕ∞ω)+1 ≤ 2)
    have he : extDeriv (functionForm n f)=
        fun y ↦ ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℂ) (0 : Fin 1) (fderiv ℝ f y) := by
      funext y
      exact differential_function n f y
    rw [he]
    exact (ofSubsingletonLIE (𝕜 := ℝ) (E := Model n) (F := ℂ) (0 : Fin 1)).toContinuousLinearEquiv.differentiableAt.comp x
      (hh.differentiableAt (by norm_num))
  rw [codifferentialOne_coefficient n hd]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have h := (((oneCoefficient n i).restrictScalars ℝ).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have he : (fun y ↦ oneCoefficient n i (extDeriv (functionForm n f) y))=
      fun y ↦ fderiv ℝ f y (frame n i) := funext (fun y ↦ oneCoefficient_differential n f y i)
  rw [← he]
  exact congrArg (fun L : Model n →L[ℝ] ℂ ↦ L (frame n i)) h.symm

end ANNS.EuclideanHodge
