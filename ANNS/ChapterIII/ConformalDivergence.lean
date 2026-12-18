module

public import ANNS.ChapterIII.ConformalMatrix
public import ANNS.ChapterI.GreeneLaplacian
public import ANNS.ChapterI.GreeneRealGreen

/-! # ANNS III.2.76. The positive Laplace–Beltrami expression of I.8.66 in the conformal metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 950000
namespace ANNS.ChapterIII.Pluriharmonic.Metrics

open Complex ComplexTangent Wirtinger Levi Filter Set Metric
open scoped Topology ContDiff ComplexConjugate Classical

open OneOne FubiniStudy

variable {n : ℕ}

open ANNS.GreeneWu ANNS.EllipticLocal MeasureTheory

def metric : Divergence 4 := ⟨volumeDensity,fun x ↦ (gram x)⁻¹⟩

theorem metric_good : metric.Good univ := by
  constructor
  · change ContDiffOn ℝ ∞ volumeDensity _
    rw [funext density_square]
    exact (factor_smooth.pow 2).contDiffOn
  · intro x _
    change 0 < volumeDensity x
    rw [density_square]
    exact pow_pos (factor_pos x) 2
  · intro i j
    simp only [metric,inverse,Matrix.smul_apply,smul_eq_mul]
    exact ((factor_smooth.inv (fun x ↦ (factor_pos x).ne')).mul contDiff_const).contDiffOn
  · exact fun x _ ↦ (positive x).inv

theorem metric_coeff (i j : Fin 4) (x : R4) : metric.coeff i j x = gram x i j :=
  congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ ↦ M i j) (weighted_inverse x)

theorem linear_rd (i : Fin 4) (x : R4) : rd i linear x = if i = 0 then 1 else 0 := by
  have h : HasFDerivAt linear (ContinuousLinearMap.proj 0 : R4 →L[ℝ] ℝ) x :=
    (ContinuousLinearMap.proj 0 : R4 →L[ℝ] ℝ).hasFDerivAt
  rw [rd,h.fderiv]
  simp [Pi.basisFun_apply,Pi.single_apply,eq_comm]

theorem factor_rd (x : R4) : rd 0 factor x = 2 * factor x := by
  have h := ((linear_smooth.differentiable (by simp) x).hasFDerivAt.const_mul (2:ℝ)).exp
  unfold rd factor
  rw [h.fderiv]
  change Real.exp (2 * linear x) * (2 * rd 0 linear x) = _
  rw [linear_rd,ite_eq_left rfl,mul_one,mul_comm]

theorem metric_flux (i j : Fin 4) :
    metric.flux linear i j = if i = 0 ∧ j = 0 then factor else 0 := by
  funext y
  by_cases hj : j = 0
  · subst j
    simp [Divergence.flux,metric_coeff,linear_rd,gram,Matrix.one_apply]
    split <;> simp
  simp [Divergence.flux,linear_rd,hj]

theorem single_flux (x : R4) (i j : Fin 4) :
    rd i (metric.flux linear i j) x = if i = 0 then if j = 0 then 2 * factor x else 0 else 0 := by
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [metric_flux,hj,factor_rd]
    simp [metric_flux,hj,rd]
  simp [metric_flux,hi,rd]

theorem flux_sum (x : R4) :
    (∑ i, ∑ j, rd i (metric.flux linear i j) x) = 2 * factor x := by
  rw [Finset.sum_eq_single 0]
  · simp [single_flux]
  · intro i _ hi
    simp [single_flux,hi]
  · simp

theorem conformal_laplacian (x : R4) : metric.delta linear x = -2 * Real.exp (-2 * x 0) := by
  rw [Divergence.delta,flux_sum]
  change -(volumeDensity x)⁻¹ * (2 * factor x) = _
  rw [density_square,show Real.exp (-2 * x 0) = (factor x)⁻¹ by
    rw [factor,linear,neg_mul,Real.exp_neg]]
  have h := (factor_pos x).ne'
  field_simp

theorem nonharmonic (x : R4) : metric.delta linear x ≠ 0 := by
  rw [conformal_laplacian]
  exact mul_ne_zero (by norm_num) (Real.exp_pos _).ne'

theorem green_identity {g : R4 → ℝ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    (∫ y, volumeDensity y * (-2 * Real.exp (-2 * y 0)) * g y) =
      ∫ y, volumeDensity y * metric.energy linear g y := by
  have he := metric_good.real_green isOpen_univ linear_smooth.contDiffOn hg hc (subset_univ _)
  simp only [Divergence.weighted,conformal_laplacian] at he
  exact he

end ANNS.ChapterIII.Pluriharmonic.Metrics
