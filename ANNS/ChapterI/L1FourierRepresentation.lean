module

public import Mathlib.Analysis.Distribution.Sobolev
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

/-! # Actual continuous representatives from an L1 Fourier transform

The inverse Fourier integral is embedded through its genuine L-infinity class.
The distribution identity follows from Fubini against Schwartz tests, without
assuming an inversion formula for pointwise representatives. This supplies a
Sobolev embedding interface for the local regularity argument in ANNS I.8.37.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap FourierTransform BoundedContinuousFunction

namespace ANNS.FourierRegularity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

def boundedDistribution (f : E →ᵇ F) : 𝓢'(E,F) :=
  ((f.memLp_top (μ := volume)).toLp f : Lp F ∞ volume)

theorem boundedDistribution_apply (f : E →ᵇ F) (φ : 𝓢(E,ℂ)) :
    boundedDistribution f φ = ∫ x,φ x • f x := by
  rw [boundedDistribution,Lp.toTemperedDistribution_apply]
  apply integral_congr_ae
  filter_upwards [(f.memLp_top (μ := volume)).coeFn_toLp] with x hx
  rw [hx]

def inverseContinuous (f : Lp F 1 (volume : Measure E)) : E →ᵇ F :=
  (Real.Lp.fourierTransform f).compContinuous ⟨fun x ↦ -x,continuous_neg⟩

omit [CompleteSpace F] in
theorem inverseContinuous_apply (f : Lp F 1 (volume : Measure E)) (x : E) :
    inverseContinuous f x = 𝓕⁻ (f : E → F) x := by
  exact (Real.fourierInv_eq_fourier_neg (f : E → F) x).symm

theorem inverseContinuous_distribution (f : Lp F 1 (volume : Measure E)) :
    boundedDistribution (inverseContinuous f) = 𝓕⁻ (f : 𝓢'(E,F)) := by
  ext φ
  rw [boundedDistribution_apply,TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply]
  simp_rw [inverseContinuous_apply]
  have hflip : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    simp [real_inner_comm]
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.lsmul ℂ ℂ) (L := -innerₗ E) (μ := volume) (ν := volume)
    (f := (φ : E → ℂ)) (g := (f : E → F))
    Real.continuous_fourierChar (by
      simp only [LinearMap.neg_apply]
      exact (continuous_inner : Continuous (fun p : E × E ↦ inner ℝ p.1 p.2)).neg)
    φ.integrable (L1.integrable_coeFn f)
  rw [hflip] at h
  simpa [SchwartzMap.fourierInv_coe] using! h.symm

theorem continuous_representative_of_fourier_l1 {u : 𝓢'(E,F)}
    (f : Lp F 1 (volume : Measure E)) (hf : 𝓕 u = (f : 𝓢'(E,F))) :
    boundedDistribution (inverseContinuous f) = u := by
  rw [inverseContinuous_distribution,← hf,fourierInv_fourier_eq]

end ANNS.FourierRegularity
