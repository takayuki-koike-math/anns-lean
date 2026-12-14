module

public import ANNS.ChapterI.ManifoldHomotopyLinear
public import ANNS.ChapterI.BundleCompactOperators
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-! # The constructed manifold homotopy is continuous on the actual Frechet spaces

For each point and tangent tuple, the integrand is a genuine continuous
function on the compact time interval. Point evaluations and the closed
graph theorem give uniform continuity in the input form. The interval
integral bound then proves continuity of each output evaluation, and the
already established Frechet closed graph criterion proves continuity of H.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Set Function Bundle MeasureTheory TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ANNS.ManifoldHomotopy
open ManifoldExteriorDerivative ManifoldSimplexCurrents ManifoldFormMaps

variable {E M V N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace N] [ChartedSpace V N] [IsManifold 𝓘(ℝ,V) ∞ N]
    (A : SmoothBundle.AdaptedCenters (E := E) (Fin 1 → ℂ) (Trivial M (Fin 1 → ℂ)))
    (D : SmoothBundle.AdaptedCenters (E := V) (Fin 1 → ℂ) (Trivial N (Fin 1 → ℂ)))
    (H : Data (E := E) (M := M) (V := V) (N := N)) {p : ℕ}

def alternatingEvaluation (v : Fin p → V) : (V [⋀^Fin p]→L[ℝ] ℂ) →L[ℂ] ℂ where
  toFun η := η v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (ContinuousAlternatingMap.uniformContinuous_eval_const v).continuous

def compactTime : Compacts ℝ := ⟨uIcc 0 1,isCompact_uIcc⟩

include D in
theorem form_integrand_continuous (f : SmoothForms (m := p+1) A) (x : N) :
    ContinuousOn (integrand (V := V) H.map (scalarForm A f) x) (uIcc (0 : ℝ) 1) := by
  obtain ⟨j,hj⟩ := D.modelCover.covers x
  exact integrand_continuous H A _ (coordinate_smooth A f)
    (D.chart j) (D.modelCover.chart_smooth j) hj

def scalarIntegrandLM (x : N) (v : Fin p → V) : SmoothForms (m := p+1) A →ₗ[ℂ] C(compactTime,ℂ) where
  toFun f := ⟨fun t ↦ integrand (V := V) H.map (scalarForm A f) x t v,
    ((alternatingEvaluation v).continuous.comp_continuousOn
      (form_integrand_continuous A D H f x)).domRestrict⟩
  map_add' f g := by
    apply ContinuousMap.ext
    intro t
    exact congrArg (fun η : V [⋀^Fin p]→L[ℝ] ℂ ↦ η v) (integrand_add A H f g x t)
  map_smul' z f := by
    apply ContinuousMap.ext
    intro t
    exact congrArg (fun η : V [⋀^Fin p]→L[ℝ] ℂ ↦ η v) (integrand_smul A H z f x t)

def scalarIntegrand (x : N) (v : Fin p → V) : SmoothForms (m := p+1) A →L[ℂ] C(compactTime,ℂ) where
  toLinearMap := scalarIntegrandLM A D H x v
  cont := (A.formCover (Fin (p+1))).continuous_compactOperator _ (fun t ↦ by
    exact (scalarEvaluation A (H.map (t,x)) (fun i ↦
      mfderiv (𝓘(ℝ,ℝ).prod 𝓘(ℝ,V)) 𝓘(ℝ,E) H.map (t,x)
        (Matrix.vecCons (1,0) (fun j ↦ (0,v j)) i))).continuous)

theorem operator_evaluation (f : SmoothForms (m := p+1) A) (x : N) (v : Fin p → V) :
    scalarEvaluation D x v (operator A D H f)=
      ∫ t in (0 : ℝ)..1,integrand (V := V) H.map (scalarForm A f) x t v := by
  rw [scalarEvaluation_apply,operator_scalarForm]
  change alternatingEvaluation v (∫ t in (0 : ℝ)..1,integrand (V := V) H.map (scalarForm A f) x t)=_
  exact ((alternatingEvaluation v).intervalIntegral_comp_comm
    (form_integrand_integrable A D H f x)).symm

theorem operator_evaluation_bound (f : SmoothForms (m := p+1) A) (x : N) (v : Fin p → V) :
    ‖scalarEvaluation D x v (operator A D H f)‖ ≤ ‖scalarIntegrand A D H x v f‖ := by
  rw [operator_evaluation]
  have hb : ‖∫ t in (0 : ℝ)..1,integrand (V := V) H.map (scalarForm A f) x t v‖ ≤
      ‖scalarIntegrand A D H x v f‖ * |1-(0 : ℝ)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const
      (fun t ht ↦ (scalarIntegrand A D H x v f).norm_coe_le_norm ⟨t,uIoc_subset_uIcc ht⟩)
  simpa only [sub_zero,abs_one,mul_one] using hb

theorem operator_continuous : Continuous (operatorLM A D H (p := p)) := by
  apply continuous_of_scalarEvaluations A D
  intro x v
  let L := (scalarEvaluation D x v).toLinearMap.comp (operatorLM A D H)
  let R := scalarIntegrand A D H x v
  let q : Seminorm ℂ (SmoothForms (m := p+1) A) := (normSeminorm ℂ C(compactTime,ℂ)).comp R.toLinearMap
  apply (norm_withSeminorms ℂ ℂ).continuous_of_continuous_comp L
  intro _
  apply Seminorm.continuous_of_le (q := q)
  · exact continuous_norm.comp R.continuous
  · exact fun f ↦ operator_evaluation_bound A D H f x v

def operatorCLM : SmoothForms (m := p+1) A →L[ℂ] SmoothForms (m := p) D :=
  ⟨operatorLM A D H,operator_continuous A D H⟩

theorem operatorCLM_apply (f : SmoothForms (m := p+1) A) : operatorCLM A D H f=operator A D H f := rfl

end ANNS.ManifoldHomotopy
