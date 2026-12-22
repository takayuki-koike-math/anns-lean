module

public import ANNS.ChapterIII.PluriharmonicParts
public import ANNS.ChapterIII.DbarKernel

/-! # ANNS III.2.77. The (1,0)-differential, the Cauchy–Riemann test and holomorphic coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f g : E → ℂ} {x : E} {U : Set E} {n m : ℕ}

def del (f : E → ℂ) (x : E) : E →L[ℂ] ℂ where
  toLinearMap := complexDifferential f x
  cont := by
    change Continuous (fun v ↦ (fderiv ℝ f x v - I * fderiv ℝ f x (I • v)) / 2)
    fun_prop

def form (f : E → ℂ) (x : E) := (del f x).restrictScalars ℝ

theorem form_apply (f : E → ℂ) (x v : E) : form f x v = D f x v := rfl

theorem differentiable_of_Db (hf : DifferentiableAt ℝ f x) (he : ∀ v, Db f x v = 0) :
    HasFDerivAt f (del f x) x := by
  apply hasFDerivAt_of_restrictScalars ℝ hf.hasFDerivAt
  ext v
  rw [real_deriv,he,add_zero]
  rfl

theorem del_smooth (hf : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (form f) x := by
  let J : E →L[ℝ] E := I • ContinuousLinearMap.id ℝ E
  have he : form f = (fun y ↦ (2:ℂ)⁻¹ •
      (fderiv ℝ f y - I • (fderiv ℝ f y).comp J)) := by
    funext y
    ext v
    change (fderiv ℝ f y v - I * fderiv ℝ f y (I • v)) / 2 =
      (2:ℂ)⁻¹ * (fderiv ℝ f y v - I * fderiv ℝ f y (I • v))
    ring
  rw [he]
  have h := hf.fderiv_right (m := 1) (by norm_num)
  exact (h.sub ((h.clm_comp (contDiffAt_const (c := J))).const_smul I)).const_smul _

theorem form_second (hf : ContDiffAt ℝ 2 f x) (u v : E) :
    fderiv ℝ (form f) x u v = fderiv ℝ (fun z ↦ D f z v) x u := by
  have hh := ((del_smooth hf).differentiableAt (by simp)).hasFDerivAt
  have he := ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp x hh).fderiv
  exact (congrArg (fun A : E →L[ℝ] ℂ ↦ A u) he).symm

theorem analytic_coefficients {U : Set (H n)} {g : H n → ℂ} (ho : IsOpen U)
    (hg : On U g) (v : H n) : AnalyticOnNhd ℂ (fun z ↦ D g z v) U := by
  apply (Hartogs.separate_iff_analytic ho).mp
  intro z hz i
  have h := hg z hz
  exact Holomorphic.separate_of_Db ((smooth_D h.1 v).differentiableAt (by simp))
    ((mixed h.1 _ _).trans (h.2 _ _))

end ANNS.ChapterIII.Pluriharmonic
