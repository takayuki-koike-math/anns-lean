module

public import Mathlib.Analysis.Distribution.Sobolev

/-! # Euclidean vector-valued Laplacian reverse regularity

An actual Fourier-multiplier identity gives the converse Sobolev estimate
in every finite dimension, with arbitrary complete complex Hilbert fibers.
Mathlib uses the positive sum of second derivatives for `Laplacian.laplacian`;
ANNS uses its negative. The normalization below records the factor `2*pi`.
This is a Euclidean constant-coefficient theorem, not a chart-patching input.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open TemperedDistribution FourierTransform MeasureTheory
open scoped SchwartzMap Laplacian

namespace ANNS.EuclideanRegularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F]

section normed
variable [NormedSpace ℂ F]

theorem multiplier_add {g h : E → ℂ} (hg : g.HasTemperateGrowth)
    (hh : h.HasTemperateGrowth) (u : 𝓢'(E,F)) :
    fourierMultiplierCLM F (g+h) u=fourierMultiplierCLM F g u+fourierMultiplierCLM F h u := by
  simp only [fourierMultiplierCLM_apply,smulLeftCLM_add hg hh]
  simp

theorem bessel_two (u : 𝓢'(E,F)) :
    besselPotential E F 2 u=u+fourierMultiplierCLM F (fun x : E ↦ (‖x‖^2 : ℝ)) u := by
  have he : (fun x : E ↦ (((1+‖x‖^2)^(2/2 : ℝ) : ℝ) : ℂ))=
      (fun _ : E ↦ (1 : ℂ))+(fun x : E ↦ ((‖x‖^2 : ℝ) : ℂ)) := by
    ext x
    simp
  rw [besselPotential,he,multiplier_add (by fun_prop) (by fun_prop)]
  simp

theorem bessel_two_laplacian (u : 𝓢'(E,F)) :
    besselPotential E F 2 u=u+(((-(2*Real.pi)^2 : ℝ) : ℂ)⁻¹) • (Δ u) := by
  rw [bessel_two,TemperedDistribution.laplacian_eq_fourierMultiplierCLM]
  congr 1
  rw [← Complex.coe_smul,smul_smul,inv_mul_cancel₀,one_smul]
  exact_mod_cast neg_ne_zero.mpr (pow_ne_zero 2 (mul_ne_zero (by norm_num) Real.pi_ne_zero))

variable [CompleteSpace F]

theorem laplacian_reverse {s : ℝ} {u : 𝓢'(E,F)} (hu : MemSobolev s 2 u)
    (hΔ : MemSobolev s 2 (Δ u)) : MemSobolev (s+2) 2 u := by
  have h := hu.add (hΔ.smul (((-(2*Real.pi)^2 : ℝ) : ℂ)⁻¹))
  rw [← bessel_two_laplacian,memSobolev_besselPotential_iff] at h
  simpa [add_comm] using h

theorem laplacian_l2_reverse {u : 𝓢'(E,F)}
    (hu : MemSobolev 0 2 u) (hΔ : MemSobolev 0 2 (Δ u)) : MemSobolev 2 2 u := by
  simpa using laplacian_reverse hu hΔ

theorem negative_laplacian_reverse {s : ℝ} {u : 𝓢'(E,F)}
    (hu : MemSobolev s 2 u) (hΔ : MemSobolev s 2 (-Δ u)) : MemSobolev (s+2) 2 u :=
  laplacian_reverse hu (by simpa using hΔ.neg)

end normed

variable [InnerProductSpace ℂ F] [CompleteSpace F]

theorem laplacian_characterization (s : ℝ) (u : 𝓢'(E,F)) :
    MemSobolev (s+2) 2 u ↔ MemSobolev s 2 u ∧ MemSobolev s 2 (Δ u) := by
  constructor
  · intro h
    exact ⟨h.mono (by linarith),by simpa using h.laplacian⟩
  · rintro ⟨hu,hΔ⟩
    exact laplacian_reverse hu hΔ

end ANNS.EuclideanRegularity
