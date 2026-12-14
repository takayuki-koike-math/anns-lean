module

public import ANNS.ChapterI.LocalFormCurrents
public import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! # Integration over a compact parametrized domain, toward ANNS I.8.20

The functional integrates the actual pullback of a differential form along a
C1 map into a real vector space. Compactness supplies its bound, and its
support is contained in the compact image of the parameter domain. General
manifold targets and their atlas gluing are separate remaining work.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace MeasureTheory

namespace ANNS.ParametrizedForms
open ExteriorPairing

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (σ : V → E) (hσ : ContDiff ℝ 1 σ) (v : ι → V)

def derivativeFrame (x : V) : ι → E := fun i ↦ fderiv ℝ σ x (v i)

omit [Fintype ι] in
include hσ in
theorem derivativeFrame_continuous : Continuous (derivativeFrame σ v) := by
  have hD := hσ.continuous_fderiv one_ne_zero
  unfold derivativeFrame
  fun_prop

def pullbackValue (η : E → Form E ℂ ι) (x : V) : ℂ := η (σ x) (derivativeFrame σ v x)

include hσ in
theorem pullbackValue_continuous (η : E → Form E ℂ ι) (hη : Continuous η) :
    Continuous (pullbackValue σ v η) := by
  have hs := hσ.continuous
  have hv := derivativeFrame_continuous σ hσ v
  unfold pullbackValue
  fun_prop

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsLocallyFiniteMeasure μ]
    (K : Compacts V)

include hσ

theorem pullbackValue_integrable (η : E → Form E ℂ ι) (hη : Continuous η) :
    IntegrableOn (pullbackValue σ v η) K μ :=
  (pullbackValue_continuous σ hσ v η hη).continuousOn.integrableOn_compact K.isCompact

omit [BorelSpace V] in
/-- The bound is derived from the actual derivative on the compact parameter domain. -/
theorem integral_bound : ∃ c : ℝ,0 ≤ c ∧ ∀ η : BoundedContinuousFunction E (Form E ℂ ι),
    ‖∫ x in K,pullbackValue σ v η x ∂μ‖ ≤ c * ‖η‖ := by
  have hv := derivativeFrame_continuous σ hσ v
  have hc : Continuous (fun x ↦ ∏ i,‖derivativeFrame σ v x i‖) := by fun_prop
  obtain ⟨d,hd⟩ := K.isCompact.exists_bound_of_continuousOn hc.continuousOn
  let D := max d 0
  have hD : 0 ≤ D := le_max_right _ _
  have hp (x : V) (hx : x ∈ K) : (∏ i,‖derivativeFrame σ v x i‖) ≤ D := by
    have hh := hd x hx
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))] at hh
    exact hh.trans (le_max_left _ _)
  refine ⟨D * μ.real K,mul_nonneg hD ENNReal.toReal_nonneg,?_⟩
  intro η
  calc
    _ ≤ (D * ‖η‖) * μ.real K := norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top
      (fun x hx ↦ ((η (σ x)).le_opNorm _).trans (by
        calc
          _ ≤ ‖η‖ * D := mul_le_mul (η.norm_coe_le_norm (σ x)) (hp x hx)
            (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)
          _ = D * ‖η‖ := mul_comm _ _))
    _ = _ := by ring

def integralLM : BoundedContinuousFunction E (Form E ℂ ι) →ₗ[ℂ] ℂ where
  toFun η := ∫ x in K,pullbackValue σ v η x ∂μ
  map_add' η θ := by
    change (∫ x in K,η (σ x) (derivativeFrame σ v x)+θ (σ x) (derivativeFrame σ v x) ∂μ)=_
    exact integral_add (pullbackValue_integrable σ hσ v μ K η η.continuous)
      (pullbackValue_integrable σ hσ v μ K θ θ.continuous)
  map_smul' c η := by
    change (∫ x in K,c • η (σ x) (derivativeFrame σ v x) ∂μ)=_
    exact integral_smul c _

def integralCLM : BoundedContinuousFunction E (Form E ℂ ι) →L[ℂ] ℂ :=
  (integralLM σ hσ v μ K).mkContinuous (integral_bound σ hσ v μ K).choose
    (integral_bound σ hσ v μ K).choose_spec.2

/-- A compactly supported current on the actual test-form LF space of the vector space E. -/
def current : StrongDual ℂ (TestFunction (⊤ : Opens E) (Form E ℂ ι) ⊤) :=
  (integralCLM σ hσ v μ K).comp (TestFunction.toBoundedContinuousFunctionCLM ℂ)

theorem current_apply (η : TestFunction (⊤ : Opens E) (Form E ℂ ι) ⊤) :
    current σ hσ v μ K η = ∫ x in K,η (σ x) (derivativeFrame σ v x) ∂μ := rfl

theorem current_vanishes_off_image (η : TestFunction (⊤ : Opens E) (Form E ℂ ι) ⊤)
    (hη : ∀ y ∈ σ '' (K : Set V),η y=0) : current σ hσ v μ K η=0 := by
  rw [current_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem K.isCompact.measurableSet] with x hx
  rw [hη _ (mem_image_of_mem σ hx)]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem image_compact : IsCompact (σ '' (K : Set V)) := K.isCompact.image hσ.continuous

end ANNS.ParametrizedForms
