module

public import ANNS.ChapterIII.PositiveCurrent

/-! # ANNS III.1.5. Positive smooth densities give locally finite measures -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 395000

namespace ANNS.ChapterIII.Bidegree

open Complex
open scoped ComplexConjugate Classical

open ComplexTangent TopologicalSpace Filter Set
open scoped ContDiff Topology
open scoped TensorProduct

open MeasureTheory Matrix Positivity
open scoped ComplexOrder Matrix

variable {n p q : ℕ} {Ω : Opens (H n)}

open scoped NNReal ENNReal

variable (μ : Measure (H n)) {f : H n → ℂ}

/-- The regular distribution attached to a coefficient function. Its integral
formula holds for every locally integrable coefficient. -/
def regular (Ω : Opens (H n)) (f : H n → ℂ) : Current Ω :=
  TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ) μ f

theorem regular_apply (hf : LocallyIntegrableOn f Ω μ) (φ : Test Ω) :
    regular μ Ω f φ = ∫ x, f x * φ x ∂μ := by
  rw [regular, TestFunction.integralAgainstBilinCLM_eq_integral hf]
  simp only [ContinuousLinearMap.mul_apply',mul_comm]

theorem regular_integrable (hf : LocallyIntegrableOn f Ω μ) (φ : Test Ω) :
    Integrable (fun x ↦ f x * φ x) μ := by
  simpa only [ContinuousLinearMap.mul_apply',mul_comm] using
    φ.integrable_bilin (ContinuousLinearMap.mul ℂ ℂ) hf

variable [IsLocallyFiniteMeasure μ]

theorem measure_of_nonneg (hf : ContinuousOn f Ω) (hp : ∀ x ∈ Ω, 0 ≤ f x) :
    IsPositiveMeasure Ω (regular μ Ω f) := by
  let r := fun x ↦ (f x).re.toNNReal
  have hr : AEMeasurable r (μ.restrict Ω) :=
    (continuous_real_toNNReal.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn hf)).aestronglyMeasurable
      Ω.isOpen.measurableSet |>.aemeasurable
  have he (x : H n) (hx : x ∈ Ω) : ((r x : ℝ) : ℂ) = f x := by
    obtain ⟨c,hc,h⟩ := (nonneg_iff_coeff _).mp (hp x hx)
    simp only [r,h,ofReal_re,Real.coe_toNNReal _ hc]
  have hfi := hf.locallyIntegrableOn (μ := μ) Ω.isOpen.measurableSet
  refine ⟨(μ.restrict Ω).withDensity (fun x ↦ r x),?_,?_⟩
  · apply (locallyIntegrableOn_iff Ω.isOpen.isLocallyClosed).mpr
    intro K hK hKc
    rw [IntegrableOn, MeasureTheory.restrict_withDensity hKc.measurableSet,
      integrable_withDensity_iff_integrable_smul₀ hr.restrict,Measure.restrict_restrict_of_subset hK]
    refine (hfi.integrableOn_compact_subset hK hKc).integrable.congr ?_
    filter_upwards [ae_restrict_mem hKc.measurableSet] with x hx
    change f x = (r x : ℝ) • (1:ℂ)
    rw [Complex.real_smul,he _ (hK hx),mul_one]
  · intro φ
    rw [regular_apply μ hfi,integral_withDensity_eq_integral_smul₀ hr,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (H n)))
        (fun x hx ↦ by rw [φ.zero_on_compl hx,Pi.zero_apply,mul_zero])]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    change f x * φ x = (r x : ℝ) • φ x
    rw [Complex.real_smul,he x hx]

end ANNS.ChapterIII.Bidegree
