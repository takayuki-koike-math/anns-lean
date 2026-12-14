module

public import ANNS.ChapterI.CircleZeroNorm

/-! # The ANNS orthonormal Fourier basis in the actual chart L² space

The basis vectors are smooth `z^n / sqrt (2*pi)` sections. The representation
map includes the exact normalization from probability Haar measure to
Euclidean arclength. This is a Hilbert basis, not just an orthogonal family.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function Filter Topology MeasureTheory
open scoped ContDiff Manifold Classical lp

namespace ANNS.CircleStandard
open CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

abbrev ChartCircleL2 := (bundleCover (2*Real.pi)).SobolevSpace (bundlePartition (2*Real.pi)) 0

theorem sqrtPeriod_complex_ne : (Real.sqrt (2*Real.pi) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr circle_period_pos).ne'

def chartFourierRepresentation : ChartCircleL2 ≃ₗᵢ[ℂ] CompactDiagonal.L2 ℤ where
  toLinearEquiv := (chartFourierEquiv 0).toLinearEquiv.trans
    ((LinearEquiv.smulOfNeZero ℂ (Space 0) (Real.sqrt (2*Real.pi) : ℂ) sqrtPeriod_complex_ne).trans
      (normalizedEquiv 0).toLinearEquiv)
  norm_map' u := by
    change ‖normalizedEquiv 0 ((Real.sqrt (2*Real.pi) : ℂ) • chartFourierEquiv 0 u)‖=‖u‖
    rw [(normalizedEquiv 0).norm_map,norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),chartFourierEquiv_zero_norm u]

def chartFourierBasis : HilbertBasis ℤ ℂ ChartCircleL2 := HilbertBasis.ofRepr chartFourierRepresentation

def normalizedMonomial (n : ℤ) : smoothCircle :=
  (Real.sqrt (2*Real.pi) : ℂ)⁻¹ • smoothFourierMonomial n

theorem normalizedMonomial_apply (n : ℤ) (x : AddCircle (2*Real.pi)) :
    (normalizedMonomial n).val x=(unitCircleHomeomorph x : ℂ)^n/(Real.sqrt (2*Real.pi) : ℂ) := by
  change (Real.sqrt (2*Real.pi) : ℂ)⁻¹*fourier n x=_
  rw [fourier_unitCircle_zpow,div_eq_mul_inv,mul_comm]

theorem chartFourierRepresentation_coefficient (u : ChartCircleL2) (n : ℤ) :
    chartFourierRepresentation u n=annsCoefficient 0 (chartFourierEquiv 0 u) n := by
  change (Real.sqrt (2*Real.pi) : ℂ)*normalizedEquiv 0 (chartFourierEquiv 0 u) n=_
  simp only [annsCoefficient,coefficient,rootWeight,weight,Real.sqrt_one,
    Complex.ofReal_one,div_one]

theorem chartFourierBasis_eq (n : ℤ) :
    chartFourierBasis n=(bundleCover (2*Real.pi)).sobolevInclusion (bundlePartition (2*Real.pi)) 0
      (smoothFamily (bundleCover (2*Real.pi)) (normalizedMonomial n)) := by
  apply chartFourierRepresentation.injective
  change chartFourierBasis.repr (chartFourierBasis n)=_
  rw [chartFourierBasis.repr_self]
  apply lp.ext
  funext m
  rw [chartFourierRepresentation_coefficient,chartFourierEquiv_inclusion]
  simp only [annsCoefficient,smoothFourierLM_coefficient]
  change lp.single (E := fun _ : ℤ ↦ ℂ) 2 n (1 : ℂ) m=(Real.sqrt (2*Real.pi) : ℂ)*
    fourierCoeff ((Real.sqrt (2*Real.pi) : ℂ)⁻¹ • (fourier n : AddCircle (2*Real.pi) → ℂ)) m
  rw [fourierCoeff.const_smul,fourierCoeff_fourier]
  simp only [lp.coeFn_single,Pi.single_apply,smul_eq_mul]
  by_cases hm : m=n
  · subst m
    simp only [ite_true,mul_one,mul_inv_cancel₀ sqrtPeriod_complex_ne]
  · simp only [ite_eq_right hm,mul_zero]

theorem chartFourierBasis_orthonormal : Orthonormal ℂ chartFourierBasis := chartFourierBasis.orthonormal

theorem chartFourierBasis_hasSum (u : ChartCircleL2) :
    HasSum (fun n ↦ annsCoefficient 0 (chartFourierEquiv 0 u) n • chartFourierBasis n) u := by
  simpa only [chartFourierBasis,chartFourierRepresentation_coefficient] using chartFourierBasis.hasSum_repr u

end ANNS.CircleStandard
