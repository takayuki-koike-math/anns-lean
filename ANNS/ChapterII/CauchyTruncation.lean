module

public import ANNS.ChapterII.CauchyKernelLimit

/-! # ANNS Exercise II.1(i). Integration by parts for the smoothed logarithmic potential -/

@[expose] public section
noncomputable section

open MeasureTheory Metric Filter Topology TopologicalSpace ANNS.OneVariable ANNS.OneVariable.Radial

namespace ANNS.ChapterII

open scoped ContDiff Laplacian ComplexConjugate

namespace CauchyOperator

variable {a : ℝ}

theorem weight_deriv (ha : 0 < a) (c z : ℂ) :
    weight a c z = (2:ℂ)⁻¹ * ((↑(D 1 (potential a c) z):ℂ) -
      Complex.I * D Complex.I (potential a c) z) := by
  have hc : conj (z-c) = (↑(z.re-c.re):ℂ) - Complex.I * ↑(z.im-c.im) := by
    apply Complex.ext <;> simp
    ring
  rw [D_potential ha, D_potential ha, weight, Complex.inv_def, hc]
  simp [Radial.dot,Radial.sqr,Radial.slope,Complex.normSq_eq_norm_sq]
  ring

theorem transfer (ha : 0 < a) (c : ℂ) (ψ : Test (⊤ : Opens ℂ)) :
    (∫ z, weight a c z * ψ z) = - ∫ z, potential a c z • dz ψ z := by
  have hs := potential_smooth ha c
  have hi (e : ℂ) : Integrable (fun z ↦ D e (potential a c) z • ψ z) :=
    (D_smooth hs e).continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      ψ.contDiff.continuous ψ.hasCompactSupport
  have hj (e : ℂ) : Integrable (fun z ↦ potential a c z • D e ψ z) :=
    hs.continuous.locallyIntegrable.integrable_smul_right_of_hasCompactSupport
      (D_smooth ψ.contDiff e).continuous (ψ.hasCompactSupport.fderiv_apply ℝ e)
  have h (e : ℂ) := derivative_moving ψ.contDiff ψ.hasCompactSupport
    (g := potential a c) (fun _ _ ↦ hs.contDiffAt) e
  have hw (z : ℂ) : weight a c z * ψ z = (2:ℂ)⁻¹ *
      (D 1 (potential a c) z • ψ z - Complex.I * (D Complex.I (potential a c) z • ψ z)) := by
    rw [weight_deriv ha]
    simp only [Complex.real_smul]
    ring
  have hd (z : ℂ) : potential a c z • dz ψ z = (2:ℂ)⁻¹ *
      (potential a c z • D 1 ψ z - Complex.I * (potential a c z • D Complex.I ψ z)) := by
    simp only [dz,ContinuousLinearMap.comp_apply,testScale_apply,sub_apply,smul_apply,
      smul_eq_mul, direction_apply, Complex.real_smul]
    ring
  simp only [hw,hd,integral_const_mul,integral_sub (hi 1) ((hi Complex.I).const_mul Complex.I),
    integral_sub (hj 1) ((hj Complex.I).const_mul Complex.I), h]
  ring

theorem kernel_dbar (c : ℂ) (φ : Test (⊤ : Opens ℂ)) :
    (∫ z, (z-c)⁻¹ * dbar φ z) = -(Real.pi:ℂ) * φ c := by
  apply tendsto_nhds_unique (weight_limit c (dbar φ))
  have h := ((logDist_limit φ.contDiff φ.hasCompactSupport c).const_mul (4:ℂ)⁻¹).neg
  rw [fundamental_solution φ.contDiff φ.hasCompactSupport c,Complex.real_smul] at h
  convert h.congr' _ using 1
  · congr 1
    push_cast
    ring
  filter_upwards [self_mem_nhdsWithin] with a ha
  rw [transfer ha,← integral_const_mul]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z ↦ by
    simp only [wirtinger,Complex.real_smul]
    ring

end CauchyOperator

end ANNS.ChapterII
