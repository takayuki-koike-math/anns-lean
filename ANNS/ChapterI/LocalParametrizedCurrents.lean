module

public import ANNS.ChapterI.ParametrizedFormCurrents
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # Compact parameter integrals act continuously on all continuous form fields

The parametrization need only be C1 on an open neighborhood of the compact
domain. The target form need not be bounded or compactly supported. Continuity
uses the actual compact-open topology and the compact image seminorm.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Function Filter Topology TopologicalSpace MeasureTheory

namespace ANNS.LocalParametrizedForms
open ExteriorPairing

variable {V E ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (σ : V → E) {U : Set V} (hU : IsOpen U) (hσ : ContDiffOn ℝ 1 σ U)
    (K : Compacts V) (hKU : (K : Set V) ⊆ U) (v : ι → V)

def compactPullback : C(E,Form E ℂ ι) →L[ℂ] C(K,Form E ℂ ι) :=
  ContinuousMap.compCLM ℂ (Form E ℂ ι)
    ⟨fun x ↦ σ x,hσ.continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ hKU x.property)⟩

include hU hσ hKU

omit [Fintype ι] in
theorem derivativeFrame_continuous :
    Continuous (fun x : K ↦ ParametrizedForms.derivativeFrame σ v x) := by
  have hd : Continuous (fun x : K ↦ fderiv ℝ σ x) :=
    (hσ.continuousOn_fderiv_of_isOpen hU le_rfl).comp_continuous continuous_subtypeVal
      (fun x ↦ hKU x.property)
  exact continuous_pi (fun i ↦ hd.clm_apply continuous_const)

theorem pullbackValue_continuous (η : C(E,Form E ℂ ι)) :
    Continuous (fun x : K ↦ ParametrizedForms.pullbackValue σ v η x) := by
  have hs : Continuous (fun x : K ↦ σ x) :=
    hσ.continuousOn.comp_continuous continuous_subtypeVal (fun x ↦ hKU x.property)
  have hv := derivativeFrame_continuous σ hU hσ K hKU v
  have hη : Continuous (fun x : K ↦ η (σ x)) := η.continuous.comp hs
  unfold ParametrizedForms.pullbackValue
  exact (continuous_eval : Continuous (fun p : Form E ℂ ι × (ι → E) ↦ p.1 p.2)).comp
    (hη.prodMk hv)

variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [IsLocallyFiniteMeasure μ]

theorem pullbackValue_integrable (η : C(E,Form E ℂ ι)) :
    IntegrableOn (ParametrizedForms.pullbackValue σ v η) K μ := by
  have hc : ContinuousOn (ParametrizedForms.pullbackValue σ v η) (K : Set V) :=
    continuousOn_iff_continuous_domRestrict.mpr
    (pullbackValue_continuous σ hU hσ K hKU v η)
  exact hc.integrableOn_compact K.isCompact

omit [BorelSpace V] in
/-- Only the uniform norm on the actual compact parameter image occurs in the bound. -/
theorem integral_bound : ∃ c : ℝ,0 ≤ c ∧ ∀ η : C(E,Form E ℂ ι),
    ‖∫ x in K,ParametrizedForms.pullbackValue σ v η x ∂μ‖ ≤
      c * ‖compactPullback σ hσ K hKU η‖ := by
  have hv := derivativeFrame_continuous σ hU hσ K hKU v
  have hc : Continuous (fun x : K ↦ ∏ i,‖ParametrizedForms.derivativeFrame σ v x i‖) := by fun_prop
  obtain ⟨d,hd⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let D := max d 0
  have hD : 0 ≤ D := le_max_right _ _
  have hp (x : K) : (∏ i,‖ParametrizedForms.derivativeFrame σ v x i‖) ≤ D := by
    have hh := hd x (mem_univ x)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))] at hh
    exact hh.trans (le_max_left _ _)
  refine ⟨D*μ.real K,mul_nonneg hD ENNReal.toReal_nonneg,?_⟩
  intro η
  calc
    _ ≤ (D*‖compactPullback σ hσ K hKU η‖)*μ.real K :=
      norm_setIntegral_le_of_norm_le_const K.isCompact.measure_lt_top (fun x hx ↦
        ((η (σ x)).le_opNorm _).trans (by
          calc
            _ ≤ ‖compactPullback σ hσ K hKU η‖ * D :=
              mul_le_mul ((compactPullback σ hσ K hKU η).norm_coe_le_norm ⟨x,hx⟩)
                (hp ⟨x,hx⟩) (Finset.prod_nonneg (fun _ _ ↦ norm_nonneg _))
                (norm_nonneg (compactPullback σ hσ K hKU η))
            _ = _ := mul_comm _ _))
    _ = _ := by ring

def integralLM : C(E,Form E ℂ ι) →ₗ[ℂ] ℂ where
  toFun η := ∫ x in K,ParametrizedForms.pullbackValue σ v η x ∂μ
  map_add' η θ := by
    change (∫ x in K,η (σ x) (ParametrizedForms.derivativeFrame σ v x)+
      θ (σ x) (ParametrizedForms.derivativeFrame σ v x) ∂μ)=_
    exact integral_add (pullbackValue_integrable σ hU hσ K hKU v μ η)
      (pullbackValue_integrable σ hU hσ K hKU v μ θ)
  map_smul' z η := by
    change (∫ x in K,z • η (σ x) (ParametrizedForms.derivativeFrame σ v x) ∂μ)=_
    exact integral_smul z _

/-- A compact-carrier functional on all continuous forms, with their compact-open topology. -/
def current : StrongDual ℂ C(E,Form E ℂ ι) where
  toLinearMap := integralLM σ hU hσ K hKU v μ
  cont := by
    obtain ⟨c,hc,hb⟩ := integral_bound σ hU hσ K hKU v μ
    let R := compactPullback (ι := ι) σ hσ K hKU
    let q : Seminorm ℂ C(E,Form E ℂ ι) :=
      c.toNNReal • (normSeminorm ℂ C(K,Form E ℂ ι)).comp R.toLinearMap
    apply (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp
      (integralLM σ hU hσ K hKU v μ)
    intro _
    apply Seminorm.continuous_of_le (q := q)
    · change Continuous (fun η ↦ (c.toNNReal : ℝ)*‖R η‖)
      have hn : Continuous (norm : C(K,Form E ℂ ι) → ℝ) := by
        exact @continuous_norm C(K,Form E ℂ ι) inferInstance
      exact continuous_const.mul (hn.comp R.continuous)
    · intro η
      change ‖integralLM σ hU hσ K hKU v μ η‖ ≤ (c.toNNReal : ℝ)*‖R η‖
      rw [Real.coe_toNNReal _ hc]
      exact hb η

theorem current_apply (η : C(E,Form E ℂ ι)) :
    current σ hU hσ K hKU v μ η=
      ∫ x in K,η (σ x) (ParametrizedForms.derivativeFrame σ v x) ∂μ := rfl

theorem current_vanishes_off_image (η : C(E,Form E ℂ ι))
    (hη : ∀ y ∈ σ '' (K : Set V),η y=0) : current σ hU hσ K hKU v μ η=0 := by
  rw [current_apply]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem K.isCompact.measurableSet] with x hx
  rw [hη _ (mem_image_of_mem σ hx)]
  rfl

end ANNS.LocalParametrizedForms
