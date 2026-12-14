module

public import ANNS.ChapterI.CircleDerivativeRegularity
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! # The circle-period calculation in Appendix, Mini-Exercise I.8.48(iii)

A smooth periodic coefficient is a derivative exactly when its period
integral vanishes. The coefficient quotient by actual periodic derivatives
is one dimensional. `CircleDeRhamCohomology` identifies this calculation with
the existing native manifold-form quotient. Transfer to the punctured plane
remains separate; this module does not claim the whole exercise.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology MeasureTheory
open scoped lp ContDiff Classical

namespace ANNS.CircleSobolev
local instance : Fact (0 < 2*Real.pi) := ⟨circle_period_pos⟩

def averageLM : smoothCircle →ₗ[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 0).toLinearMap.comp
    ((normalizedEquiv 0).toLinearMap.comp (smoothFourierLM 0))

theorem averageLM_fourier (f : smoothCircle) : averageLM f=fourierCoeff f.val 0 := by
  change normalizedEquiv 0 (smoothFourierLM 0 f) 0=fourierCoeff f.val 0
  have h := smoothFourierLM_coefficient 0 f 0
  simpa only [coefficient,rootWeight_zero,Complex.ofReal_one,div_one] using h

def periodLM : smoothCircle →ₗ[ℂ] ℂ := (2*Real.pi : ℂ) • averageLM

theorem periodLM_integral (f : smoothCircle) :
    periodLM f=∫ t in (0 : ℝ)..2*Real.pi,f.val (t : AddCircle (2*Real.pi)) := by
  change (2*Real.pi : ℂ)*averageLM f=_
  rw [averageLM_fourier,fourierCoeff_eq_intervalIntegral f.val 0 0]
  simp only [neg_zero,fourier_zero,zero_add,smul_eq_mul]
  have hp : (2*Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  simp only [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_ofNat]
  field_simp [hp]

theorem average_derivative (m : ℕ) (hm : 0 < m) (f : smoothCircle) :
    averageLM (smoothDerivative m f)=0 := by
  rw [averageLM_fourier,smoothDerivative_fourier]
  simp [hm.ne']

theorem exists_primitive_iff_average_zero (f : smoothCircle) :
    (∃ g : smoothCircle,smoothDerivative 1 g=f) ↔ averageLM f=0 := by
  constructor
  · rintro ⟨g,rfl⟩
    exact average_derivative 1 zero_lt_one g
  · intro hf
    let u := inverseDerivative 0 1 (smoothFourierLM 0 f)
    have hconst : constantMode 0 (smoothFourierLM 0 f)=0 := by
      apply coefficient_injective 0
      funext n
      rw [constantMode_coefficient]
      have h0 : coefficient 0 (smoothFourierLM 0 f) 0=0 := by
        rw [smoothFourierLM_coefficient,← averageLM_fourier,hf]
      simp only [h0,ite_self]
      simp [coefficient]
    have he : derivative 0 1 u=smoothFourierLM 0 f := by
      have H := derivative_inverseDerivative 0 1 (smoothFourierLM 0 f)
      simpa only [hconst,add_zero] using H
    obtain ⟨g,_,hg⟩ := derivative_regular 0 1 u f he
    exact ⟨g,hg⟩

theorem derivative_range_eq_average_kernel : (smoothDerivativeLM 1).range=averageLM.ker := by
  ext f
  change (∃ g : smoothCircle,smoothDerivative 1 g=f) ↔ averageLM f=0
  exact exists_primitive_iff_average_zero f

theorem average_surjective : Surjective averageLM := by
  intro c
  refine ⟨c • smoothFourierMonomial 0,?_⟩
  rw [map_smul,averageLM_fourier]
  change c*fourierCoeff (fourier 0 : C(AddCircle (2*Real.pi),ℂ)) 0=c
  rw [fourierCoeff_fourier]
  simp

abbrev PeriodicFirstCohomology := smoothCircle ⧸ (smoothDerivativeLM 1).range

def periodicFirstCohomologyEquiv : PeriodicFirstCohomology ≃ₗ[ℂ] ℂ := by
  unfold PeriodicFirstCohomology
  rw [derivative_range_eq_average_kernel]
  exact averageLM.quotKerEquivOfSurjective average_surjective

theorem periodicFirstCohomology_finrank : Module.finrank ℂ PeriodicFirstCohomology=1 := by
  rw [periodicFirstCohomologyEquiv.finrank_eq]
  exact Module.finrank_self ℂ

theorem exists_primitive_iff_period_zero (f : smoothCircle) :
    (∃ g : smoothCircle,smoothDerivative 1 g=f) ↔
      (∫ t in (0 : ℝ)..2*Real.pi,f.val (t : AddCircle (2*Real.pi)))=0 := by
  rw [exists_primitive_iff_average_zero,← periodLM_integral]
  change averageLM f=0 ↔ (2*Real.pi : ℂ)*averageLM f=0
  rw [mul_eq_zero]
  simp [Real.pi_ne_zero]

end ANNS.CircleSobolev
