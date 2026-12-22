module

public import ANNS.ChapterIII.RealHodgeComparison

/-! # ANNS III.2.76. The volume density and the inverse of the metric exp(2x¹)g₀. -/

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

abbrev R4 := RealModel 2
def linear (x : R4) : ℝ := x 0
def factor (x : R4) : ℝ := Real.exp (2 * linear x)
def gram (x : R4) : Matrix (Fin 4) (Fin 4) ℝ := factor x • 1
def volumeDensity (x : R4) : ℝ := Real.sqrt (gram x).det

theorem factor_pos (x : R4) : 0 < factor x := Real.exp_pos _

theorem linear_smooth : ContDiff ℝ ∞ linear := contDiff_apply ℝ (fun _ : Fin 4 ↦ ℝ) 0

theorem factor_smooth : ContDiff ℝ ∞ factor := (contDiff_const.mul linear_smooth).exp

theorem positive (x : R4) : (gram x).PosDef := Matrix.PosDef.one.smul (factor_pos x)

theorem inverse (x : R4) :
    (gram x)⁻¹ = (factor x)⁻¹ • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  apply Matrix.inv_eq_left_inv
  rw [gram,Matrix.smul_mul,one_mul,smul_smul,inv_mul_cancel₀ (factor_pos x).ne',one_smul]

theorem density_square (x : R4) : volumeDensity x = factor x ^ 2 := by
  rw [volumeDensity,gram,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
    show factor x ^ 4 = (factor x ^ 2)^2 by ring,Real.sqrt_sq (_root_.sq_nonneg _)]

theorem density (x : R4) : volumeDensity x = Real.exp (4 * x 0) := by
  rw [density_square,factor,linear,pow_two,← Real.exp_add]
  congr 1
  ring

theorem weighted_inverse (x : R4) :
    volumeDensity x • (gram x)⁻¹ = gram x := by
  rw [density_square,inverse,smul_smul,pow_two,mul_assoc,mul_inv_cancel₀ (factor_pos x).ne',
    mul_one,gram]

theorem linear_pull : (fun x : R4 ↦ ((linear x) : ℂ)) = u ∘ join 2 :=
  funext fun x ↦ (linear_formula x).symm

end ANNS.ChapterIII.Pluriharmonic.Metrics
