module

public import ANNS.ChapterI.CircleScalarSmoothRange

/-! # Actual circle L² energy and the first Sobolev norm

The coefficient energy is the Haar integral of Re(a)|f|². A pointwise lower
bound on Re(a) therefore gives the true L² quadratic-form lower bound.
Parseval gives the exact H¹ norm as the sum of the zeroth and first L² norms.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical ComplexConjugate

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩
local notation "μ" => AddCircle.haarAddCircle (T := 2*Real.pi)

theorem circle_continuous_integrable {F : Type*} [NormedAddCommGroup F]
    {f : AddCircle (2*Real.pi) → F} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem smoothL2_norm_sq (f : smoothCircle) : ‖smoothL2 f‖^2=∫ x,‖f.val x‖^2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ,smoothL2_eq_toLp,ContinuousMap.inner_toLp,
    ← integral_re (circle_continuous_integrable (by fun_prop : Continuous (fun x ↦ f.val x*conj (f.val x))))]
  apply integral_congr_ae
  filter_upwards [] with x
  change (f.val x*conj (f.val x)).re=‖f.val x‖^2
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.ofReal_re]

theorem smoothMultiplier_energy (a f : smoothCircle) :
    (inner ℂ (smoothL2 f) (smoothL2 (smoothMultiplyLM a f))).re=
      ∫ x,(a.val x).re*‖f.val x‖^2 ∂μ := by
  rw [smoothL2_eq_toLp,smoothL2_eq_toLp,ContinuousMap.inner_toLp]
  change (∫ x,(a.val x*f.val x)*conj (f.val x) ∂μ).re=_
  rw [← RCLike.re_eq_complex_re,← integral_re (circle_continuous_integrable (by fun_prop :
    Continuous (fun x ↦ (a.val x*f.val x)*conj (f.val x))))]
  apply integral_congr_ae
  filter_upwards [] with x
  change ((a.val x*f.val x)*conj (f.val x)).re=_
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,RCLike.re_eq_complex_re]

theorem smoothMultiplier_energy_lower (a f : smoothCircle) (c : ℝ)
    (hc : ∀ x,c ≤ (a.val x).re) :
    c*‖smoothL2 f‖^2 ≤ (inner ℂ (smoothL2 f) (smoothL2 (smoothMultiplyLM a f))).re := by
  rw [smoothMultiplier_energy,smoothL2_norm_sq,← integral_const_mul]
  apply integral_mono (circle_continuous_integrable (by fun_prop)) (circle_continuous_integrable (by fun_prop))
  intro x
  exact mul_le_mul_of_nonneg_right (hc x) (sq_nonneg _)

theorem smoothDerivative_comp (k l : ℕ) (f : smoothCircle) :
    smoothDerivative k (smoothDerivative l f)=smoothDerivative (k+l) f := by
  apply smoothFourierLM_injective 0
  apply coefficient_injective 0
  funext n
  simp only [smoothFourierLM_coefficient,smoothDerivative_fourier,pow_add,mul_assoc]

theorem smoothH1_norm_sq (f : smoothCircle) :
    ‖smoothFourierLM 1 f‖^2=‖smoothL2 f‖^2+‖smoothL2 (smoothDerivative 1 f)‖^2 := by
  have h := coefficient_hasSum 1 (smoothFourierLM 1 f)
  have h0 := coefficient_hasSum 0 (smoothFourierLM 0 f)
  have h1 := coefficient_hasSum 0 (smoothFourierLM 0 (smoothDerivative 1 f))
  simp only [smoothFourierLM_coefficient,weight,one_mul,smoothDerivative_fourier,pow_one,
    norm_mul,norm_mul,Complex.norm_I,mul_one,mul_pow] at h h0 h1
  have hh : ∀ n : ℤ,‖(n : ℂ)‖^2=|(n : ℝ)|^2 := by
    intro n
    rw [← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs]
  simp_rw [hh] at h1
  have hs := h0.add h1
  have he : (fun n : ℤ ↦ (1+|(n : ℝ)|^2)*‖fourierCoeff f.val n‖^2)=
      (fun n : ℤ ↦ ‖fourierCoeff f.val n‖^2+|(n : ℝ)|^2*‖fourierCoeff f.val n‖^2) := by
    funext n
    ring
  rw [he] at h
  have hn := h.unique hs
  change ‖smoothFourierLM 1 f‖^2=‖zeroFourierEquiv (smoothFourierLM 0 f)‖^2+
    ‖zeroFourierEquiv (smoothFourierLM 0 (smoothDerivative 1 f))‖^2
  rw [zeroFourierEquiv.norm_map,zeroFourierEquiv.norm_map]
  exact hn

end ANNS.CircleSobolev
