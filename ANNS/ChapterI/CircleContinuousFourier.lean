module

public import ANNS.ChapterI.CircleFourierAbsoluteConvergence

/-! # Bounded synthesis of continuous circle Fourier derivatives

For every `m < k`, the `m`th Fourier derivative has a continuous representative,
obtained by convergence in the sup norm of continuous functions. The
assignment from the Fourier Sobolev space is a continuous complex-linear map.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter Topology MeasureTheory
open scoped lp Classical

namespace ANNS.CircleSobolev

section Synthesis
variable {T : ℝ} [Fact (0 < T)]

def fourierSynthesis : lp (fun _ : ℤ ↦ ℂ) 1 →L[ℂ] C(AddCircle T,ℂ) :=
  (lp.tsumCLM ℂ ℤ C(AddCircle T,ℂ)).comp
    (lp.mapCLM 1 (fun n ↦ (ContinuousLinearMap.id ℂ ℂ).smulRight (fourier (T := T) n))
      zero_le_one (fun n ↦ by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro z
        change ‖z • fourier (T := T) n‖ ≤ 1*‖z‖
        rw [norm_smul,fourier_norm,mul_one,one_mul]))

theorem fourierSynthesis_hasSum (v : lp (fun _ : ℤ ↦ ℂ) 1) :
    HasSum (fun n ↦ v n • fourier (T := T) n) (fourierSynthesis v) := by
  have hn : Summable (fun n ↦ ‖v n‖) := by simpa using v.property.summable
  have hs : Summable (fun n ↦ v n • fourier (T := T) n) := by
    apply Summable.of_norm
    simpa only [norm_smul,fourier_norm,mul_one] using hn
  exact hs.hasSum

theorem fourierSynthesis_hasSum_apply (v : lp (fun _ : ℤ ↦ ℂ) 1) (x : AddCircle T) :
    HasSum (fun n ↦ v n*fourier n x) (fourierSynthesis v x) :=
  (ContinuousMap.evalCLM ℂ x).hasSum (fourierSynthesis_hasSum v)

theorem fourierSynthesis_coefficients (v : lp (fun _ : ℤ ↦ ℂ) 1) :
    fourierCoeff (fourierSynthesis (T := T) v)=v := by
  apply fourierCoeff_eq_of_hasSum_of_summable_norm
  · intro x
    simpa only [smul_eq_mul,mul_comm] using fourierSynthesis_hasSum_apply v x
  · simpa using v.property.summable

end Synthesis

local instance continuous_period_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

def continuousDerivative {k m : ℕ} (hmk : m < k) : Space k →L[ℂ] C(AddCircle (2*Real.pi),ℂ) :=
  fourierSynthesis.comp (derivativeCoefficientsL1 hmk)

theorem continuousDerivative_hasSum {k m : ℕ} (hmk : m < k) (u : Space k) :
    HasSum (fun n : ℤ ↦ (((n : ℂ)*Complex.I)^m*coefficient k u n) • fourier n)
      (continuousDerivative hmk u) := by
  simpa only [continuousDerivative,ContinuousLinearMap.comp_apply,derivativeCoefficientsL1_apply]
    using fourierSynthesis_hasSum (derivativeCoefficientsL1 hmk u)

theorem continuousDerivative_hasSum_apply {k m : ℕ} (hmk : m < k) (u : Space k)
    (x : AddCircle (2*Real.pi)) :
    HasSum (fun n : ℤ ↦ (((n : ℂ)*Complex.I)^m*coefficient k u n)*fourier n x)
      (continuousDerivative hmk u x) := by
  simpa only [continuousDerivative,ContinuousLinearMap.comp_apply,derivativeCoefficientsL1_apply] using
    fourierSynthesis_hasSum_apply (derivativeCoefficientsL1 hmk u) x

theorem continuousDerivative_coefficients {k m : ℕ} (hmk : m < k) (u : Space k) (n : ℤ) :
    fourierCoeff (continuousDerivative hmk u) n=((n : ℂ)*Complex.I)^m*coefficient k u n := by
  change fourierCoeff (fourierSynthesis (derivativeCoefficientsL1 hmk u)) n=_
  rw [fourierSynthesis_coefficients,derivativeCoefficientsL1_apply]

theorem continuousRepresentative_injective {k : ℕ} (hk : 0 < k) : Injective (continuousDerivative hk) := by
  intro u v h
  apply coefficient_injective k
  funext n
  have H := congrArg (fun f : C(AddCircle (2*Real.pi),ℂ) ↦ fourierCoeff f n) h
  simpa only [continuousDerivative_coefficients,pow_zero,one_mul] using H

theorem continuousRepresentative_toLp {k : ℕ} (hk : 0 < k) (u : Space k) :
    ContinuousMap.toLp 2 (AddCircle.haarAddCircle (T := 2*Real.pi)) ℂ (continuousDerivative hk u)=
      toCircleL2 k u := by
  apply (fourierBasis (T := 2*Real.pi)).repr.injective
  apply lp.ext
  funext n
  simp only [fourierBasis_repr,fourierCoeff_toLp,continuousDerivative_coefficients,
    toCircleL2_coefficient,pow_zero,one_mul]

theorem continuousDerivative_norm_le {k m : ℕ} (hmk : m < k) (u : Space k) :
    ‖continuousDerivative hmk u‖ ≤ ‖continuousDerivative hmk‖*‖u‖ :=
  (continuousDerivative hmk).le_opNorm u

end ANNS.CircleSobolev
